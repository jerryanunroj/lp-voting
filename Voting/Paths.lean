import Voting.Model

/-! Section 5.1. The complete bipartite graph with prescribed edge
lengths. Walks alternate between the two parts. Contracting a three-edge
walk proves that no indirect route can shorten a prescribed edge. -/
noncomputable section
namespace Voting.Paths
variable {V C : Type} (f : V → C → ℝ)

/-- A walk, indexed by its two endpoints and its real length. -/
inductive Walk : V ⊕ C → V ⊕ C → ℝ → Prop
  | stay (x) : Walk x x 0
  | toCand (v c) {y r} : Walk (.inr c) y r → Walk (.inl v) y (f v c + r)
  | toVoter (c v) {y r} : Walk (.inl v) y r → Walk (.inr c) y (f v c + r)

def shortest (x y : V ⊕ C) := sInf {r | Walk f x y r}

variable {f} {x y z : V ⊕ C} {r s : ℝ}
theorem edge (v : V) (c : C) : Walk f (.inl v) (.inr c) (f v c) := by
  simpa using Walk.toCand (f := f) v c (.stay _)
theorem back (c : C) (v : V) : Walk f (.inr c) (.inl v) (f v c) := by
  simpa using Walk.toVoter (f := f) c v (.stay _)

theorem Walk.append (h : Walk f x y r) (g : Walk f y z s) : Walk f x z (r+s) := by
  induction h with
  | stay => simpa using g
  | toCand v c _ ih => rw [add_assoc]; exact .toCand _ _ (ih g)
  | toVoter c v _ ih => rw [add_assoc]; exact .toVoter _ _ (ih g)

theorem Walk.reverse (h : Walk f x y r) : Walk f y x r := by
  induction h with
  | stay => exact .stay _
  | toCand v c _ ih => rw [add_comm]; exact ih.append (back c v)
  | toVoter c v _ ih => rw [add_comm]; exact ih.append (edge v c)

theorem Walk.nonneg (h : Walk f x y r) (hn : ∀ v c, 0 ≤ f v c) : 0 ≤ r := by
  induction h with
  | stay => exact le_rfl
  | toCand v c _ ih => exact add_nonneg (hn v c) ih
  | toVoter c v _ ih => exact add_nonneg (hn v c) ih

/-- At a candidate, include the length of a possible preceding edge.
This is the induction invariant for three-edge contraction. -/
theorem Walk.contract (h : Walk f x y r)
    (hd : ∀ i a j b, f i b ≤ f i a + f j a + f j b) {b : C} (hy : y = .inr b) :
    match x with
    | .inl v => f v b ≤ r
    | .inr a => ∀ v, f v b ≤ f v a + r := by
  induction h with
  | stay x => subst x; simp
  | toCand v c _ ih => exact ih hy v
  | toVoter c j _ ih =>
    intro i
    have h' := ih hy
    exact (hd i c j b).trans (by rw [add_assoc]; gcongr)

variable [Nonempty V] [Nonempty C]

theorem connected (f : V → C → ℝ) (x y : V ⊕ C) : {r | Walk f x y r}.Nonempty := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨c⟩ := (inferInstance : Nonempty C)
  rcases x with i|a <;> rcases y with j|b
  · exact ⟨_,(edge i c).append (back c j)⟩
  · exact ⟨_,edge i b⟩
  · exact ⟨_,back a j⟩
  · exact ⟨_,(back a v).append (edge v b)⟩

omit [Nonempty V] [Nonempty C] in
theorem Walk.bound (h : Walk f x y r) (hn : ∀ v c, 0 ≤ f v c) : shortest f x y ≤ r :=
  csInf_le (s := {r | Walk f x y r}) ⟨0,fun _ g => Walk.nonneg g hn⟩ h

@[instance_reducible] def graphMetric (f : V → C → ℝ) (hn : ∀ v c, 0 ≤ f v c) : PseudoMetricSpace (V ⊕ C) where
  dist := shortest f
  dist_self i := le_antisymm ((Walk.stay i).bound hn)
    (le_csInf (connected f _ _) fun _ h => Walk.nonneg h hn)
  dist_comm i j := congrArg sInf (Set.ext fun _ => ⟨Walk.reverse,Walk.reverse⟩)
  dist_triangle i j k := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (connected f i j) fun r hr => ?_
    rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
    refine le_csInf (connected f j k) fun s hs => ?_
    rw [sub_le_iff_le_add,add_comm]
    exact (Walk.append hr hs).bound hn

theorem exact_edge (hn : ∀ v c, 0 ≤ f v c)
    (hd : ∀ i a j b, f i b ≤ f i a + f j a + f j b) (v : V) (b : C) :
    shortest f (.inl v) (.inr b) = f v b :=
  le_antisymm ((edge v b).bound hn) (le_csInf (connected f _ _) fun _ h =>
    Walk.contract h hd rfl)

/-- Identify vertices at distance zero. This makes the prescribed
distances into a realization in a genuine metric space. -/
theorem realization {p : Profile V C} (hn : ∀ v c, 0 ≤ f v c)
    (hd : ∀ i a j b, f i b ≤ f i a + f j a + f j b)
    (ho : ∀ v a b, p.pref v a b → f v a ≤ f v b) :
    ∃ (Y : Type) (_ : MetricSpace Y) (x : Scene p Y), ∀ v b, dist (x.v v) (x.z b) = f v b := by
  let := graphMetric f hn
  let V' (v : V) := SeparationQuotient.mk (Sum.inl (β := C) v)
  let C' (b : C) := SeparationQuotient.mk (Sum.inr (α := V) b)
  have he (v b) : dist (V' v) (C' b) = f v b :=
    (SeparationQuotient.dist_mk _ _).trans (exact_edge hn hd v b)
  refine ⟨SeparationQuotient (V ⊕ C),inferInstance,⟨V',C',?_⟩,he⟩
  exact fun v a b h => (he v a).le.trans ((ho _ _ _ h).trans_eq (he v b).symm)

end Voting.Paths
