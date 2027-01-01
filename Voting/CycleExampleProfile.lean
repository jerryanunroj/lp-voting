import Voting.Model

/-! Section 2.2. The Condorcet cycle on three voters and three candidates, its cyclic
symmetry, and the bound of two for the uniform lottery in every metric space. The candidates
`A`, `B`, `C` are `0`, `1`, `2`, and so are the voters `1`, `2`, `3` of the paper. -/
noncomputable section
namespace Voting.Condorcet

abbrev Label := Fin 3

/-- The ballots `A ≻ B ≻ C`, `B ≻ C ≻ A` and `C ≻ A ≻ B`. -/
def ranks : Label → Label → ℕ := ![![0,1,2],![2,0,1],![1,2,0]]

/-- The Condorcet cycle. -/
def profile : Profile Label Label :=
  ⟨ranks,show ∀ i, Function.Injective (ranks i) from
    fun i a b => by revert i a b; decide⟩

theorem pref_iff (i a b : Label) : profile.pref i a b ↔ ranks i a ≤ ranks i b := Iff.rfl

theorem ballots :
    (profile.pref 0 0 1 ∧ profile.pref 0 1 2) ∧ (profile.pref 1 1 2 ∧ profile.pref 1 2 0) ∧
      profile.pref 2 2 0 ∧ profile.pref 2 0 1 := by
  simp only [pref_iff]
  decide

/-- Relabeling voters and candidates cyclically preserves the ballots. -/
theorem ranks_shift (k i a : Label) : ranks (i+k) (a+k) = ranks i a := by
  revert k i a
  decide

theorem uniform_E (f : Label → ℝ) : (voters Label).E f = (f 0 + f 1 + f 2) / 3 := by
  simp only [Lot.E,voters,Fin.sum_univ_three,Fintype.card_fin]
  push_cast
  ring

theorem sum_shift (f : Label → ℝ) (c : Label) : f (c+0) + f (c+1) + f (c+2) = f 0 + f 1 + f 2 := by
  have h := Equiv.sum_comp (Equiv.addLeft c) f
  simpa only [Fin.sum_univ_three,Equiv.coe_addLeft] using h

section
variable {X : Type} [MetricSpace X] (x : Scene profile X)

/-- The realization after a cyclic relabeling. -/
def shift (k : Label) : Scene profile X where
  v i := x.v (i+k)
  z a := x.z (a+k)
  comp i a b h := x.comp _ _ _ (by
    rw [pref_iff,ranks_shift,ranks_shift]
    exact h)

theorem shift_cost (k a : Label) : (shift x k).cost a = x.cost (a+k) := by
  have h := sum_shift (fun i => dist (x.v i) (x.z (a+k))) k
  simp only [add_comm k] at h
  simp only [Scene.cost,uniform_E]
  exact congrArg (· / 3) h

theorem shift_uniform (k : Label) :
    (voters Label).E (shift x k).cost = (voters Label).E x.cost := by
  have h := sum_shift x.cost k
  simp only [uniform_E,shift_cost,add_comm _ k]
  rw [h]

/-- A guarantee of any lottery on the three relabeled realizations is one of the uniform
lottery. -/
theorem uniform_of_shifts {P : Lot Label} {D : ℝ} {a : Label}
    (h : ∀ k, P.E (shift x k).cost ≤ D * (shift x k).cost (a-k)) :
    (voters Label).E x.cost ≤ D * x.cost a := by
  simp only [shift_cost,sub_add_cancel] at h
  have hs := P.congr (sum_shift x.cost)
  simp only [Lot.add,Lot.const] at hs
  have hk (k : Label) : P.E (fun b => x.cost (b+k)) ≤ D * x.cost a :=
    (P.congr fun b => shift_cost x k b).symm.trans_le (h k)
  rw [uniform_E]
  linarith [hk 0,hk 1,hk 2]
end

/-- Section 2.2. The uniform lottery inherits every metric guarantee. -/
theorem uniform_general {P : Lot Label} {D : ℝ} (h : General D profile P) :
    General D profile (voters Label) :=
  fun X _ x _ => uniform_of_shifts x fun k => h X (shift x k) _

/-- Section 2.2. The uniform lottery inherits every guarantee in `ℓ_s`. -/
theorem uniform_lp {P : Lot Label} {s D : ℝ} (h : InLp s D profile P) :
    InLp s D profile (voters Label) :=
  fun d x _ => uniform_of_shifts x fun k => h d (shift x k) _

theorem rotated_E {X : Type} [MetricSpace X] (x : Scene profile X) (P : Lot Label) (k : Label) :
    (P.push (· + k)).E x.cost = P.E (shift x k).cost := by
  rw [Lot.push_E]
  exact P.congr fun a => (shift_cost x k a).symm

/-- The cyclic permutations of a lottery have the same metric guarantee. -/
theorem rotated_general {P : Lot Label} {D : ℝ} (h : General D profile P) (k : Label) :
    General D profile (P.push (· + k)) := by
  intro X _ x a
  have hh := h X (shift x k) (a-k)
  rwa [shift_cost,sub_add_cancel,← rotated_E] at hh

/-- The cyclic permutations of a lottery have the same guarantee in `ℓ_s`. -/
theorem rotated_lp {P : Lot Label} {s D : ℝ} (h : InLp s D profile P) (k : Label) :
    InLp s D profile (P.push (· + k)) := by
  intro d x a
  have hh := h d (shift x k) (a-k)
  rwa [shift_cost,sub_add_cancel,← rotated_E] at hh

/-- The average of the three cyclic permutations of a lottery is the uniform lottery. -/
theorem rotated_average (P : Lot Label) (f : Label → ℝ) :
    ((P.push (· + 0)).E f + (P.push (· + 1)).E f + (P.push (· + 2)).E f) / 3 =
      (voters Label).E f := by
  have hs := P.congr (sum_shift f)
  simp only [Lot.add,Lot.const] at hs
  rw [Lot.push_E,Lot.push_E,Lot.push_E,hs,uniform_E]

/-! The upper bound. -/
section
variable {X : Type} [MetricSpace X] (x : Scene profile X)

def d (i a : Label) := dist (x.v i) (x.z a)
/-- The total cost of a candidate, three times the social cost. -/
def T (a : Label) := d x 0 a + d x 1 a + d x 2 a
/-- The distance of a candidate from `A`. -/
def side (a : Label) := dist (x.z 0) (x.z a)

theorem total_eq (a : Label) : T x a = 3*x.cost a := by
  simp only [Scene.cost,uniform_E,T,d]
  ring

/-- The bounds on the distances and on the extra cost of each voter in Section 2.2. -/
theorem voter_bounds :
    side x 1 ≤ 2*d x 1 0 ∧ side x 2 ≤ 2*d x 2 0 ∧
    d x 0 2 - d x 0 0 ≤ side x 2 ∧ d x 0 1 - d x 0 0 ≤ side x 1 ∧
    d x 0 1 - d x 0 0 ≤ side x 2 ∧ d x 1 1 ≤ d x 1 0 ∧ d x 1 2 ≤ d x 1 0 ∧
    d x 2 2 ≤ d x 2 0 ∧ d x 2 1 - d x 2 0 ≤ side x 1 := by
  obtain ⟨⟨_,h1⟩,⟨h2,h3⟩,h4,_⟩ := ballots
  have lower (i a : Label) (h : d x i a ≤ d x i 0) : side x a ≤ 2*d x i 0 := by
    unfold d at h ⊢
    unfold side
    linarith [dist_triangle (x.z 0) (x.v i) (x.z a),dist_comm (x.z 0) (x.v i)]
  have upper (i a : Label) : d x i a - d x i 0 ≤ side x a :=
    sub_le_iff_le_add'.mpr (dist_triangle _ _ _)
  have c0 : d x 0 1 ≤ d x 0 2 := x.comp _ _ _ h1
  have c1 : d x 1 2 ≤ d x 1 0 := x.comp _ _ _ h3
  have c2 : d x 1 1 ≤ d x 1 0 := x.comp _ _ _ (profile.trans h2 h3)
  have c3 : d x 2 2 ≤ d x 2 0 := x.comp _ _ _ h4
  exact ⟨lower 1 1 c2,lower 2 2 c3,upper 0 2,upper 0 1,by linarith [upper 0 2],c2,c1,c3,
    upper 2 1⟩

/-- The chain (eq:cycle). -/
theorem chain :
    T x 1 + T x 2 - 2*T x 0 ≤ min (side x 1) (side x 2) + side x 2 + side x 1 ∧
    min (side x 1) (side x 2) + side x 2 + side x 1 ≤ 3/2*(side x 1+side x 2) ∧
    3/2*(side x 1+side x 2) ≤ 3*(d x 1 0+d x 2 0) ∧ 3*(d x 1 0+d x 2 0) ≤ 3*T x 0 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := voter_bounds x
  have h0 : 0 ≤ d x 0 0 := dist_nonneg
  have hl := min_le_left (side x 1) (side x 2)
  have hr := min_le_right (side x 1) (side x 2)
  have hm := le_min h4 h5
  unfold T
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- After the normalization `T_A = 1` every voter is within one, and both other candidates are
within two, of `A`. -/
theorem normalized_bounds (h : T x 0 = 1) : (∀ i, d x i 0 ≤ 1) ∧ ∀ a, side x a ≤ 2 := by
  obtain ⟨h1,h2,_⟩ := voter_bounds x
  have h0 (i) : 0 ≤ d x i 0 := dist_nonneg
  unfold T at h
  constructor
  · intro i
    fin_cases i
    · change d x 0 0 ≤ 1; linarith [h0 1,h0 2]
    · change d x 1 0 ≤ 1; linarith [h0 0,h0 2]
    · change d x 2 0 ≤ 1; linarith [h0 0,h0 1]
  · intro a
    fin_cases a
    · change side x 0 ≤ 2; simp [side]
    · change side x 1 ≤ 2; linarith [h0 0,h0 2]
    · change side x 2 ≤ 2; linarith [h0 0,h0 1]

/-- If the cost ratio with comparator `A` is two, all distances are those of the graph. -/
theorem equality (ht : 0 < T x 0) (he : T x 1 + T x 2 - 2*T x 0 = 3*T x 0) :
    0 < side x 2 ∧ side x 1 = side x 2 ∧ d x 0 0 = 0 ∧
    d x 1 0 = side x 2/2 ∧ d x 2 0 = side x 2/2 ∧
    d x 1 2 = side x 2/2 ∧ d x 2 2 = side x 2/2 ∧
    d x 1 1 = side x 2/2 ∧ d x 2 1 = 3*side x 2/2 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := voter_bounds x
  obtain ⟨ha,hb,hc,hd⟩ := chain x
  have h0 : 0 ≤ d x 0 0 := dist_nonneg
  have hl := min_le_left (side x 1) (side x 2)
  have hr := min_le_right (side x 1) (side x 2)
  have hs : side x 1 = side x 2 := by linarith
  unfold T at he ht hd
  have hp : 0 < side x 2 := by linarith
  refine ⟨hp,hs,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
end

end Voting.Condorcet
