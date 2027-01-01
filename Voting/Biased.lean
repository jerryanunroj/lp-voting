import Voting.Paths

/-! Section 4.1. The signed biased metric, for voters of any weights. The cross distances
on the complete bipartite graph satisfy the three-edge inequality. -/
noncomputable section
open scoped Classical
namespace Voting
variable {V C : Type} [Fintype V] [Fintype C]
variable {W : Lot V} {p : Profile V C} {P : Lot C} {L : ℝ}

theorem Lot.nonempty (W : Lot V) : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using W.total

/-- A guarantee against one fixed comparator, for every metric. -/
def AgainstBy (W : Lot V) (D : ℝ) (p : Profile V C) (P : Lot C) (a : C) :=
  ∀ (X : Type) [MetricSpace X] (x : Scene p X), P.E (x.costBy W) ≤ D * x.costBy W a

/-- The guarantee against one comparator for voters of equal weights. -/
abbrev Against [Nonempty V] (D : ℝ) (p : Profile V C) (P : Lot C) (a : C) :=
  AgainstBy (voters V) D p P a

theorem GeneralBy.against {D : ℝ} (h : GeneralBy W D p P) (a : C) : AgainstBy W D p P a :=
  fun X _ x => h X x a

theorem General.against [Nonempty V] {D : ℝ} (h : General D p P) (a : C) : Against D p P a :=
  fun X _ x => h X x a

theorem AgainstBy.biased {a : C} (g : AgainstBy W (1+2*L) p P a) (t : C → ℝ)
    (r : V → ℝ) (h : V → C → ℝ)
    (ha : t a = 0)
    (hr : ∀ v, 0 ≤ r v) (hh : ∀ v b, 0 ≤ h v b)
    (hs : ∀ v b, h v b ≤ t b ∧ t b ≤ r v + h v b)
    (ho : ∀ v i j, p.pref v i j → h v i ≤ h v j) :
    W.E (fun v => P.E (h v)) ≤ L * W.E r := by
  let f (v : V) (c : C) := r v / 2 + h v c
  let _ : Nonempty V := W.nonempty
  let _ : Nonempty C := ⟨a⟩
  have hf (v : V) (b : C) : 0 ≤ f v b := add_nonneg (div_nonneg (hr v) (by norm_num)) (hh v b)
  have hd (v j u b) : f v b ≤ f v j + f u j + f u b := by
    unfold f
    linarith [hh v j,hh u j,(hs v b).1,(hs u b).2]
  obtain ⟨Y,_,x,dist_eq⟩ := Paths.realization (p := p) hf hd
    (fun v i j hij => add_le_add_right (ho v i j hij) _)
  have hcost (b : C) : x.costBy W b = W.E r / 2 + W.E (fun v => h v b) := by
    change W.E (fun v => dist (x.v v) (x.z b)) = _
    simp only [dist_eq,f,Lot.add,Lot.div]
  have ha0 (v : V) : h v a = 0 := le_antisymm ((hs v a).1.trans_eq ha) (hh v a)
  have hbound := g _ x
  rw [hcost, P.congr hcost,Lot.add,Lot.const,Lot.swap] at hbound
  simp only [ha0,Lot.const,add_zero] at hbound
  linarith

/-- A negative suffix minimum can be replaced by zero. The same r
works after clipping because it is nonnegative. -/
theorem AgainstBy.signed {a : C} (g : AgainstBy W (1+2*L) p P a) (t : C → ℝ)
    (r : V → ℝ) (h : V → C → ℝ)
    (ha : t a = 0) (hr : ∀ v, 0 ≤ r v)
    (hs : ∀ v b, h v b ≤ t b ∧ t b ≤ r v + h v b)
    (ho : ∀ v i j, p.pref v i j → h v i ≤ h v j) :
    W.E (fun v => P.E (h v)) ≤ L * W.E r := by
  apply le_trans _ (g.biased (fun j => max (t j) 0) r
    (fun i j => max (h i j) 0) (by simp [ha]) hr (fun _ _ => le_max_right _ _) ?_ ?_)
  · exact W.mono (fun i => P.mono fun j => le_max_left _ _)
  · intro i j
    refine ⟨max_le_max (hs i j).1 le_rfl,?_⟩
    exact max_le ((hs i j).2.trans (add_le_add le_rfl (le_max_left _ _)))
      (add_nonneg (hr i) (le_max_right _ _))
  · exact fun i j k hij => max_le_max (ho i j k hij) le_rfl

theorem Against.biased [Nonempty V] {a : C} (g : Against (1+2*L) p P a) (t : C → ℝ)
    (r : V → ℝ) (h : V → C → ℝ)
    (ha : t a = 0)
    (hr : ∀ v, 0 ≤ r v) (hh : ∀ v b, 0 ≤ h v b)
    (hs : ∀ v b, h v b ≤ t b ∧ t b ≤ r v + h v b)
    (ho : ∀ v i j, p.pref v i j → h v i ≤ h v j) :
    (voters V).E (fun v => P.E (h v)) ≤ L * (voters V).E r :=
  AgainstBy.biased g t r h ha hr hh hs ho

theorem Against.signed [Nonempty V] {a : C} (g : Against (1+2*L) p P a) (t : C → ℝ)
    (r : V → ℝ) (h : V → C → ℝ)
    (ha : t a = 0) (hr : ∀ v, 0 ≤ r v)
    (hs : ∀ v b, h v b ≤ t b ∧ t b ≤ r v + h v b)
    (ho : ∀ v i j, p.pref v i j → h v i ≤ h v j) :
    (voters V).E (fun v => P.E (h v)) ≤ L * (voters V).E r :=
  AgainstBy.signed g t r h ha hr hs ho

end Voting
