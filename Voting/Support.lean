import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Topology.Algebra.Order.Field

/-! Sections 4.2 and 5.2. Points that support a candidate, and support cones. -/
noncomputable section
namespace Voting

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point `x` is at least as close to `j` as to the origin. -/
def Supports (x j : E) : Prop := ‖x - j‖ ≤ ‖x‖

/-- Lemma 5(a). -/
theorem Supports.not_opposite [StrictConvexSpace ℝ E] {x j : E} (hj : j ≠ 0) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) : ¬ (Supports x (t • j) ∧ Supports x (-(r • j))) := by
  rintro ⟨h1, h2⟩
  have hs : 0 < t + r := by positivity
  have hne : x - t • j ≠ x - -(r • j) := by
    intro h
    have : (t + r) • j = 0 := by
      rw [add_smul, ← sub_neg_eq_add, sub_eq_zero]
      exact sub_right_injective h
    exact (smul_ne_zero hs.ne' hj) this
  have h := norm_combo_lt_of_ne h1 h2 hne (div_pos hr hs) (div_pos ht hs)
    (by field_simp; ring)
  refine h.ne (congrArg norm ?_)
  match_scalars <;> field_simp <;> ring

/-- Lemma 5(b). -/
theorem Supports.scale {x j : E} (h : Supports x j) {t : ℝ} (ht : 1 ≤ t) :
    Supports (t • x) j := by
  have e : t • x - j = (t - 1) • x + (x - j) := by module
  unfold Supports at *
  calc ‖t • x - j‖ ≤ ‖(t - 1) • x‖ + ‖x - j‖ := by rw [e]; exact norm_add_le _ _
    _ ≤ (t - 1) * ‖x‖ + ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]; linarith
    _ = ‖t • x‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]; ring

/-- The support cone of `j`, equation (cone). -/
def cone (j : E) : Set E := {x | ∃ t : ℝ, 0 < t ∧ Supports x (t • j)}

theorem cone_smul {x j : E} (h : x ∈ cone j) {t : ℝ} (ht : 0 < t) : t • x ∈ cone j := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨t * r, mul_pos ht hr, ?_⟩
  unfold Supports at *
  rw [mul_smul, ← smul_sub, norm_smul, norm_smul]
  gcongr
theorem Supports.mem_cone {x j : E} (h : Supports x j) : x ∈ cone j :=
  ⟨1, one_pos, by rwa [one_smul]⟩
theorem zero_notMem_cone {j : E} (hj : j ≠ 0) : (0 : E) ∉ cone j := by
  rintro ⟨t, ht, h⟩
  simp [Supports, ht.ne', hj] at h
/-- The cone of the opposite direction. -/
theorem mem_cone_neg {x j : E} : x ∈ cone (-j) ↔ -x ∈ cone j := by
  have e (t : ℝ) : ‖-x - t • j‖ = ‖x - t • -j‖ := by rw [← norm_neg]; congr 1; module
  simp only [cone, Supports, Set.mem_ofPred_eq, e, norm_neg]
/-- Equation (opposite). -/
theorem neg_notMem_cone [StrictConvexSpace ℝ E] {x j : E} (hj : j ≠ 0) (h : x ∈ cone j) :
    -x ∉ cone j := by
  intro h'
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨r, hr, h'⟩ := mem_cone_neg.2 h'
  exact Supports.not_opposite hj ht hr ⟨h, by rwa [smul_neg] at h'⟩

end Voting
