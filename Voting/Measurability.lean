import Voting.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real

/-! Section 5.1. Sets that are measurable as soon as all distances to points are. The
sigma-algebra need not contain the open sets, and addition need not be measurable. -/
noncomputable section
open MeasureTheory
namespace Voting

/-- Monotonicity of a finite measure up to null sets. -/
theorem real_mono_ae {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono_ae h)

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]

theorem measurable_norm_of (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) :
    Measurable fun x : E => ‖x‖ := by simpa using hm 0

theorem measurableSet_closer (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) (i j : E) :
    MeasurableSet {x : E | ‖x - i‖ ≤ ‖x - j‖} := measurableSet_le (hm i) (hm j)

theorem measurableSet_supports [NormedSpace ℝ E]
    (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) (j : E) :
    MeasurableSet {x : E | Supports x j} := measurableSet_le (hm j) (measurable_norm_of hm)

theorem measurableSet_point (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) (y : E) :
    MeasurableSet {x : E | x = y} := by
  have : {x : E | x = y} = {x : E | ‖x - y‖ = 0} := by ext x; simp [sub_eq_zero]
  rw [this]
  exact measurableSet_eq_fun (hm y) measurable_const

theorem measurableSingletonClass_of (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) :
    MeasurableSingletonClass E := ⟨measurableSet_point hm⟩

variable [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- The points on the ray of `u` are those with `‖x + u‖ = ‖x‖ + ‖u‖`. -/
theorem measurableSet_ray (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) {u : E}
    (hu : u ≠ 0) : MeasurableSet {x : E | ∃ t : ℝ, 0 < t ∧ x = t • u} := by
  have : {x : E | ∃ t : ℝ, 0 < t ∧ x = t • u} =
      {x : E | ‖x - -u‖ = ‖x‖ + ‖u‖} \ {x : E | x = 0} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, smul_ne_zero ht.ne' hu⟩
      change ‖t • u - -u‖ = ‖t • u‖ + ‖u‖
      rw [sub_neg_eq_add]
      exact (SameRay.sameRay_pos_smul_left u ht).norm_add
    · rintro ⟨h, h0⟩
      change ‖x - -u‖ = ‖x‖ + ‖u‖ at h
      rw [sub_neg_eq_add, ← sameRay_iff_norm_add] at h
      obtain ⟨t, ht, e⟩ := h.exists_pos_right h0 hu
      exact ⟨t, ht, e⟩
  rw [this]
  exact (measurableSet_eq_fun (hm _) ((measurable_norm_of hm).add_const _)).diff
    (measurableSet_point hm 0)

theorem measurableSet_neg_ray (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) {u : E}
    (hu : u ≠ 0) : MeasurableSet {x : E | ∃ t : ℝ, 0 < t ∧ x = -(t • u)} := by
  simpa only [smul_neg] using measurableSet_ray hm (neg_ne_zero.2 hu)

/-- The points strictly between the origin and `r • u`. -/
theorem measurableSet_segment (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) {u : E}
    (hu : u ≠ 0) (r : ℝ) : MeasurableSet {x : E | ∃ t : ℝ, 0 < t ∧ t < r ∧ x = t • u} := by
  have : {x : E | ∃ t : ℝ, 0 < t ∧ t < r ∧ x = t • u} =
      {x : E | ∃ t : ℝ, 0 < t ∧ x = t • u} ∩ {x : E | ‖x‖ < r * ‖u‖} := by
    have key {t : ℝ} (ht : 0 < t) : ‖t • u‖ < r * ‖u‖ ↔ t < r := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, mul_lt_mul_iff_left₀ (norm_pos_iff.2 hu)]
    ext x
    constructor
    · rintro ⟨t, ht, hr, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, (key ht).2 hr⟩
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ht, (key ht).1 h, rfl⟩
  rw [this]
  exact (measurableSet_ray hm hu).inter
    (measurableSet_lt (measurable_norm_of hm) measurable_const)

theorem measurableSet_axis (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) {u : E}
    (hu : u ≠ 0) : MeasurableSet {x : E | ∃ t : ℝ, x = t • u} := by
  have : {x : E | ∃ t : ℝ, x = t • u} = ({x : E | ∃ t : ℝ, 0 < t ∧ x = t • u} ∪
      {x : E | ∃ t : ℝ, 0 < t ∧ x = -(t • u)}) ∪ {x : E | x = 0} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact .inl (.inr ⟨-t, by linarith, by module⟩)
      · exact .inr (zero_smul ℝ u)
      · exact .inl (.inl ⟨t, h, rfl⟩)
    · rintro ((⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | rfl)
      · exact ⟨t, rfl⟩
      · exact ⟨-t, by module⟩
      · exact ⟨0, (zero_smul ℝ u).symm⟩
  rw [this]
  exact ((measurableSet_ray hm hu).union (measurableSet_neg_ray hm hu)).union
    (measurableSet_point hm 0)

theorem measurableSet_off_axis (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) {u : E}
    (hu : u ≠ 0) : MeasurableSet {x : E | ∀ t : ℝ, x ≠ t • u} := by
  convert (measurableSet_axis hm hu).compl using 1
  ext x
  exact not_exists.symm

/-- By strict convexity a point of the support cone supports `t • j` strictly for all
small `t`, so countably many `t` suffice. -/
theorem measurableSet_cone (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) {j : E}
    (hj : j ≠ 0) : MeasurableSet (cone j) := by
  have : cone j = ⋃ r : {r : ℚ // 0 < r}, {x : E | ‖x - ((r : ℚ) : ℝ) • j‖ < ‖x‖} := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨r, hr, hrt⟩ := exists_rat_btwn ht
      refine ⟨⟨r, by exact_mod_cast hr⟩, ?_⟩
      have hne : x ≠ x - t • j := fun e =>
        smul_ne_zero ht.ne' hj (sub_eq_self.1 e.symm)
      have hlt := norm_combo_lt_of_ne le_rfl h hne (a := 1 - r / t) (b := r / t)
        (by rw [sub_pos, div_lt_one ht]; exact hrt) (div_pos hr ht) (by ring)
      have e : x - (r : ℝ) • j = (1 - r / t : ℝ) • x + (r / t : ℝ) • (x - t • j) := by
        match_scalars <;> field_simp
        ring
      change ‖x - (r : ℝ) • j‖ < ‖x‖
      rwa [e]
    · rintro ⟨⟨r, hr⟩, h⟩
      exact ⟨r, by exact_mod_cast hr, le_of_lt h⟩
  rw [this]
  exact .iUnion fun r => measurableSet_lt (hm _) (measurable_norm_of hm)

theorem measurableSet_neg_cone (hm : ∀ y : E, Measurable fun x : E => ‖x - y‖) {j : E}
    (hj : j ≠ 0) : MeasurableSet {x : E | -x ∈ cone j} := by
  convert measurableSet_cone hm (neg_ne_zero.2 hj) using 1
  ext x
  exact mem_cone_neg.symm

end Voting
