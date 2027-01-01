import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Carathéodory's theorem for convex cones, as used in Appendix A.1. A nonnegative
combination of vectors in a space of dimension `h` is a nonnegative combination of at
most `h` of them. -/
namespace Voting

/-- A nonnegative combination of vectors needs at most as many of them as the dimension. -/
theorem cone_caratheodory {ι V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : ι → V) (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ V ∧ ∃ u : ι → ℝ, (∀ i ∈ t, 0 ≤ u i) ∧
      ∑ i ∈ t, u i • f i = ∑ i ∈ s, w i • f i := by
  classical
  induction s using Finset.strongInduction generalizing w with
  | H s ih =>
    by_cases hc : s.card ≤ Module.finrank ℝ V
    · exact ⟨s,subset_rfl,hc,w,hw,rfl⟩
    have hd : ¬ LinearIndependent ℝ (fun i : s => f i) := fun h =>
      hc (by simpa using h.fintype_card_le_finrank)
    obtain ⟨g,hg,a,ha⟩ := Fintype.not_linearIndependent_iff.mp hd
    -- A relation with a positive coefficient.
    obtain ⟨g,hg,a,ha⟩ : ∃ g : ι → ℝ, ∑ i ∈ s, g i • f i = 0 ∧ ∃ a ∈ s, 0 < g a := by
      let e (i : ι) : ℝ := if h : i ∈ s then g ⟨i,h⟩ else 0
      have he : ∑ i ∈ s, e i • f i = 0 := by
        rw [← Finset.sum_coe_sort,← hg]
        exact Finset.sum_congr rfl fun i _ => by simp [e]
      have hea : e a = g a := by simp [e]
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨fun i => -e i,by simp [he],a,a.2,by simpa [hea] using h⟩
      · exact ⟨e,he,a,a.2,by simpa [hea] using h⟩
    obtain ⟨b,hb,hm⟩ := (s.filter (0 < g ·)).exists_min_image (fun i => w i / g i)
      ⟨a,Finset.mem_filter.mpr ha⟩
    obtain ⟨hbs,hgb⟩ := Finset.mem_filter.mp hb
    let u (i : ι) := w i - w b / g b * g i
    have hq : 0 ≤ w b / g b := div_nonneg (hw b hbs) hgb.le
    have hu (i) (hi : i ∈ s) : 0 ≤ u i := by
      rcases le_or_gt (g i) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos hq h
        have := hw i hi
        simp only [u]
        linarith
      · have := (le_div_iff₀ h).mp (hm i (Finset.mem_filter.mpr ⟨hi,h⟩))
        simp only [u]
        linarith
    have hub : u b = 0 := by simp only [u]; field_simp; ring
    obtain ⟨t,ht,hc,v,hv,h⟩ := ih (s.erase b) (Finset.erase_ssubset hbs) u
      fun i hi => hu i (Finset.mem_of_mem_erase hi)
    refine ⟨t,ht.trans (Finset.erase_subset _ _),hc,v,hv,h.trans ?_⟩
    rw [Finset.sum_erase _ (by rw [hub,zero_smul])]
    simp only [u,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hg,smul_zero,sub_zero]

end Voting
