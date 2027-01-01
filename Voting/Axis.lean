import Voting.Limit
import Voting.Measurability

/-! Section 5.3 and Appendix D.1. The axis through a farthest candidate. -/
noncomputable section
open MeasureTheory
namespace Voting

/-- A point within `1/2` of the origin that supports a unit vector is its midpoint. -/
theorem eq_half {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    {x u : E} (h1 : ‖u‖ = 1) (hx : ‖x‖ ≤ 1/2) (h : ‖x - u‖ ≤ ‖x‖) : x = (1/2 : ℝ) • u := by
  have h2 : ‖x + (u - x)‖ = 1 := by rwa [add_sub_cancel]
  have h3 := norm_add_le x (u - x)
  rw [norm_sub_rev] at h
  have e : x = u - x := eq_of_norm_eq_of_norm_add_eq (by linarith) (by linarith)
  have e2 : (2 : ℝ) • x = u := by rw [two_smul]; nth_rw 2 [e]; abel
  rw [← e2, smul_smul]; norm_num

namespace Limit
variable (l : Limit)

/-- Equation (unit): no voter is farther than `1/2` from the origin. -/
theorem norm_v_le : ∀ᵐ ω ∂l.μ, ‖l.v ω‖ ≤ 1/2 := by
  filter_upwards [l.equal] with ω h
  linarith [l.radius _ (l.C_mem ω), norm_nonneg (l.F ω)]

/-- Equation (mid), as the statement that the labels are on two rays. -/
theorem rays : ∀ᵐ ω ∂l.μ, l.v ω ≠ 0 → (∃ t : ℝ, 0 < t ∧ l.C ω = t • l.v ω) ∧
    (∃ t : ℝ, 0 ≤ t ∧ l.S ω = -(t • l.v ω)) ∧ ∃ t : ℝ, 0 ≤ t ∧ l.F ω = -(t • l.v ω) := by
  filter_upwards [l.equal] with ω ⟨_, hS, hC, hCF, hF⟩ h0
  have opp {x : l.E} (h : ‖l.v ω - x‖ = ‖l.v ω‖ + ‖x‖) :
      ∃ t : ℝ, 0 ≤ t ∧ x = -(t • l.v ω) := by
    have : SameRay ℝ (l.v ω) (-x) := by
      rw [sameRay_iff_norm_add, ← sub_eq_add_neg, norm_neg, h]
    obtain ⟨t, ht, e⟩ := this.exists_nonneg_left h0
    exact ⟨t, ht, by rw [e, neg_neg]⟩
  refine ⟨?_, opp hS, opp hF⟩
  have : SameRay ℝ (l.v ω) (l.C ω - l.v ω) := by
    rw [sameRay_iff_norm_add, add_sub_cancel, hC, norm_sub_rev]
  obtain ⟨t, ht, e⟩ := this.exists_nonneg_left h0
  exact ⟨1 + t, by positivity, by rw [add_smul, one_smul, e, add_sub_cancel]⟩

/-- Balanced profiles satisfy the hypotheses of the first bound. -/
def toRayLimit : RayLimit := { l.toLabels with rays := l.rays }

/-- The voter and the draw are independent. -/
theorem indep_real {A B : Set l.E} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    l.μ.real {ω | l.v ω ∈ A ∧ l.b ω ∈ B} =
      l.μ.real {ω | l.v ω ∈ A} * l.μ.real {ω | l.b ω ∈ B} := by
  have h := ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.1 l.indep A B hA hB
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_mul

section groups
variable {l} {u : l.E}

theorem ne_zero_of_unit (h1 : ‖u‖ = 1) : u ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])

theorem measurable_half : MeasurableSet {ω | l.v ω = (1/2 : ℝ) • u} :=
  l.hv (measurableSet_point l.meas _)
theorem measurable_inner (h0 : u ≠ 0) :
    MeasurableSet {ω | ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ l.v ω = t • u} :=
  l.hv (measurableSet_segment l.meas h0 _)
theorem measurable_negative (h0 : u ≠ 0) :
    MeasurableSet {ω | ∃ t : ℝ, 0 < t ∧ l.v ω = -(t • u)} :=
  l.hv (measurableSet_neg_ray l.meas h0)
theorem measurable_origin : MeasurableSet {ω | l.v ω = 0} :=
  l.hv (measurableSet_point l.meas _)
theorem measurable_off (h0 : u ≠ 0) : MeasurableSet {ω | ∀ t : ℝ, l.v ω ≠ t • u} :=
  l.hv (measurableSet_off_axis l.meas h0)

end groups

/-- The voters on the positive ray are at the midpoint or strictly inside. -/
theorem positive_cases {u : l.E} (h1 : ‖u‖ = 1) {x : l.E} (hx : ‖x‖ ≤ 1/2) {t : ℝ}
    (ht : 0 < t) (e : x = t • u) :
    x = (1/2 : ℝ) • u ∨ ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ x = t • u := by
  have : t ≤ 1/2 := by rwa [e, norm_smul, h1, mul_one, Real.norm_of_nonneg ht.le] at hx
  rcases this.eq_or_lt with rfl | h
  · exact .inl e
  · exact .inr ⟨t, ht, h, e⟩

theorem smul_unit_inj {u : l.E} (h1 : ‖u‖ = 1) {s t : ℝ} (h : s • u = t • u) : s = t :=
  smul_left_injective ℝ (ne_zero_of_unit h1) h

/-- The share of voters on the positive ray. -/
theorem β_eq {u : l.E} (h1 : ‖u‖ = 1) :
    l.β u = l.μ.real ({ω | l.v ω = (1/2 : ℝ) • u} ∪
      {ω | ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ l.v ω = t • u}) := by
  refine (measureReal_union ?_ (measurable_inner (ne_zero_of_unit h1))).symm
  refine Set.disjoint_left.2 ?_
  rintro ω h ⟨t, -, ht, e⟩
  exact ht.ne (l.smul_unit_inj h1 (e.symm.trans h))

/-- The five groups around the axis partition the voters. -/
theorem shares (_hq : 0 < l.q) {u : l.E} (_hu : u ∈ l.K) (h1 : ‖u‖ = 1) :
    l.α u + l.ι u + l.θ u + l.z + l.χ u = 1 := by
  have h0 := ne_zero_of_unit h1
  have inj {s t : ℝ} (h : s • u = t • u) : s = t := l.smul_unit_inj h1 h
  change l.β u + l.θ u + l.z + l.χ u = 1
  rw [β_eq l h1]
  unfold θ z χ
  rw [← measureReal_union ?_ (measurable_negative h0), ← measureReal_union ?_ measurable_origin,
    ← measureReal_union ?_ (measurable_off h0)]
  · refine le_antisymm measureReal_le_one ?_
    refine (probReal_univ (μ := l.μ)).symm.trans_le (real_mono_ae ?_)
    filter_upwards [l.norm_v_le] with ω hω _
    by_cases h : ∀ t : ℝ, l.v ω ≠ t • u
    · exact .inr h
    push Not at h
    obtain ⟨t, e⟩ := h
    refine .inl ?_
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact .inl (.inr ⟨-t, by linarith, by rw [e]; module⟩)
    · exact .inr (e.trans (zero_smul ℝ u))
    · exact .inl (.inl (l.positive_cases h1 hω ht e))
  · refine Set.disjoint_left.2 ?_
    rintro ω (((h | ⟨t, -, -, h⟩) | ⟨t, -, h⟩) | h) h'
    · exact h' _ h
    · exact h' _ h
    · exact h' (-t) (h.trans (by module))
    · exact h' 0 (h.trans (zero_smul ℝ u).symm)
  · refine Set.disjoint_left.2 ?_
    rintro ω ((h | ⟨t, ht, -, h⟩) | ⟨t, ht, h⟩) h'
    · exact absurd (inj ((zero_smul ℝ u).trans (h'.symm.trans h))) (by norm_num)
    · exact ht.ne (inj ((zero_smul ℝ u).trans (h'.symm.trans h)))
    · refine ht.ne (inj ((zero_smul ℝ u).trans ?_))
      exact neg_eq_zero.1 (h.symm.trans h') |>.symm
  · refine Set.disjoint_left.2 ?_
    rintro ω (h | ⟨s, hs, -, h⟩) ⟨t, ht, h'⟩
    · have := inj (s := 1/2) (t := -t) (by rw [neg_smul]; exact h.symm.trans h')
      linarith
    · have := inj (s := s) (t := -t) (by rw [neg_smul]; exact h.symm.trans h')
      linarith

theorem midpoint (_hq : 0 < l.q) {u : l.E} (hu : u ∈ l.K) (h1 : ‖u‖ = 1) : l.q ≤ l.α u := by
  refine (l.balance u hu 0 l.zero_mem (ne_zero_of_unit h1)).trans (real_mono_ae ?_)
  filter_upwards [l.norm_v_le] with ω h h'
  exact eq_half h1 h (by simpa using h')

/-- Lemma 6, first part. Every candidate on the ray of `u` is at `u`. -/
theorem on_ray (hq : 0 < l.q) {u : l.E} (hu : u ∈ l.K) (h1 : ‖u‖ = 1) {t : ℝ} (ht : 0 < t)
    (hj : t • u ∈ l.K) : t = 1 := by
  have hle := l.radius _ hj
  rw [norm_smul, h1, mul_one, Real.norm_of_nonneg ht.le] at hle
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  have hij : u ≠ t • u := fun e => hne (l.smul_unit_inj h1 ((one_smul ℝ u).trans e)).symm
  refine absurd ((l.balance u hu _ hj hij).trans (real_mono_ae (B := ∅) ?_)) (by simpa using hq)
  filter_upwards [l.norm_v_le] with ω hv h
  change ‖l.v ω - u‖ ≤ ‖l.v ω - t • u‖ at h
  exfalso
  by_cases hs : ‖l.v ω - u‖ ≤ ‖l.v ω‖
  · have e := eq_half h1 hv hs
    rw [e, ← sub_smul, norm_smul, h1, Real.norm_eq_abs, mul_one] at h
    have e2 : (1/2 : ℝ) • u - u = (-(1/2) : ℝ) • u := by module
    rw [e2, norm_smul, h1, Real.norm_eq_abs, mul_one] at h
    have : |1/2 - t| < 1/2 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at h
    linarith
  · push Not at hs
    have e : l.v ω - t • u = (1 - t) • l.v ω + t • (l.v ω - u) := by module
    have := norm_add_le ((1 - t) • l.v ω) (t • (l.v ω - u))
    rw [← e, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (by linarith)] at this
    nlinarith

/-- Candidates of radius one occupy finitely many locations. -/
theorem finite_top (hq : 0 < l.q) : {u | u ∈ l.K ∧ ‖u‖ = 1}.Finite := by
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion l.μ
    (ε := ENNReal.ofReal l.q) (ENNReal.ofReal_pos.2 hq)
    (As := fun u : {u | u ∈ l.K ∧ ‖u‖ = 1} => {ω | l.v ω = (1/2 : ℝ) • (u : l.E)})
    (fun u => measurable_half) ?_ (measure_ne_top _ _)
  · refine Set.finite_coe_iff.1 (Set.finite_univ_iff.1 (h.subset fun u _ => ?_))
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (l.midpoint hq u.2.1 u.2.2)
  · intro u w huw
    refine Set.disjoint_left.2 fun ω h h' => huw (Subtype.ext ?_)
    exact smul_right_injective l.E (by norm_num : (1/2 : ℝ) ≠ 0) (h.symm.trans h')

theorem mem_positive {u : l.E} {ω : l.Ω} (h : ω ∈ ({ω | l.v ω = (1/2 : ℝ) • u} ∪
    {ω | ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ l.v ω = t • u} : Set l.Ω)) :
    ∃ t : ℝ, 0 < t ∧ l.v ω = t • u := by
  rcases h with h | ⟨t, ht, -, h⟩
  · exact ⟨1/2, by norm_num, h⟩
  · exact ⟨t, ht, h⟩

/-- If the label `S` has radius one, then the draw is opposite the voter. -/
theorem draw_opposite : ∀ᵐ ω ∂l.μ, ‖l.S ω‖ = 1 → ‖l.b ω‖ = 1 ∧
    (l.v ω = 0 ∨ ∃ t : ℝ, 0 < t ∧ l.v ω = -(t • l.b ω)) := by
  filter_upwards [l.equal] with ω h hS
  have h1 : ‖l.v ω - l.b ω‖ = ‖l.v ω‖ + 1 := by rw [h.1, h.2.1, hS]
  have hb : ‖l.b ω‖ = 1 := le_antisymm (l.radius _ (l.b_mem ω))
    (by linarith [norm_sub_le (l.v ω) (l.b ω)])
  refine ⟨hb, or_iff_not_imp_left.2 fun h0 => ?_⟩
  have : SameRay ℝ (l.v ω) (-l.b ω) := by
    rw [sameRay_iff_norm_add, ← sub_eq_add_neg, norm_neg, h1, hb]
  obtain ⟨t, ht, e⟩ := this.exists_pos_right h0 (neg_ne_zero.2 (ne_zero_of_unit hb))
  exact ⟨t, ht, by rw [e, smul_neg]⟩

/-- Lemma 6, second part. -/
theorem exists_leading (hq : 0 < l.q) (hL : 0 < l.L) : ∃ u, l.Leading u := by
  classical
  by_contra hno
  push Not at hno
  have := measurableSingletonClass_of l.meas
  set T := (l.finite_top hq).toFinset
  have hT {u : l.E} : u ∈ T ↔ u ∈ l.K ∧ ‖u‖ = 1 := Set.Finite.mem_toFinset _
  have hlt : ∑ u ∈ T, l.e u * (l.θ u + l.z) < ∑ u ∈ T, l.L * l.β u := by
    obtain ⟨u, hu⟩ := l.top
    refine Finset.sum_lt_sum_of_nonempty ⟨u, hT.2 hu⟩ fun w hw => ?_
    by_contra h
    exact hno w ⟨(hT.1 hw).1, (hT.1 hw).2, not_lt.1 h⟩
  have h0 : (0 : l.E) ∉ (T : Set l.E) := fun h => by simpa using (hT.1 h).2
  have hc := l.conserve (T : Set l.E) T.measurableSet h0
  set Z : Set l.Ω := {ω | l.v ω = 0 ∧ ‖l.C ω‖ = 1}
  have hF : l.μ.real (l.F ⁻¹' T) ≤ l.μ.real Z := by
    refine real_mono_ae ?_
    filter_upwards [l.equal] with ω h hω
    have h1 := (hT.1 hω).2
    have h2 := l.radius _ (l.C_mem ω)
    have h3 : ‖l.v ω‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact ⟨norm_eq_zero.1 h3, by linarith⟩
  have hS : l.μ.real (l.S ⁻¹' T) ≤ ∑ u ∈ T, l.e u * (l.θ u + l.z) := by
    let N (u : l.E) : Set l.E := {x | ∃ t : ℝ, 0 < t ∧ x = -(t • u)} ∪ {x | x = 0}
    calc l.μ.real (l.S ⁻¹' T)
        ≤ l.μ.real (⋃ u ∈ T, {ω | l.v ω ∈ N u ∧ l.b ω ∈ ({u} : Set l.E)}) := by
          refine real_mono_ae ?_
          filter_upwards [l.draw_opposite] with ω h hω
          obtain ⟨hb, h⟩ := h (hT.1 hω).2
          exact Set.mem_biUnion (hT.2 ⟨l.b_mem ω, hb⟩) ⟨h.symm, rfl⟩
      _ ≤ ∑ u ∈ T, l.μ.real {ω | l.v ω ∈ N u ∧ l.b ω ∈ ({u} : Set l.E)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [l.indep_real ((measurableSet_neg_ray l.meas (ne_zero_of_unit (hT.1 hu).2)).union
            (measurableSet_point l.meas 0)) (measurableSet_singleton u), mul_comm]
          exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) measureReal_nonneg
  have hC : ∑ u ∈ T, l.β u + l.μ.real Z ≤ l.μ.real (l.C ⁻¹' T) := by
    let P (u : l.E) : Set l.Ω := {ω | l.v ω = (1/2 : ℝ) • u} ∪
      {ω | ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ l.v ω = t • u}
    have hP : ∀ u ∈ T, MeasurableSet (P u) := fun u hu =>
      measurable_half.union (measurable_inner (ne_zero_of_unit (hT.1 hu).2))
    have hd : Set.PairwiseDisjoint (T : Set l.E) P := by
      intro u hu w hw huw
      refine Set.disjoint_left.2 fun ω h h' => huw ?_
      obtain ⟨t, ht, e⟩ := l.mem_positive h
      obtain ⟨s, hs, e'⟩ := l.mem_positive h'
      have hts : t = s := by
        have := congrArg norm (e.symm.trans e')
        rwa [norm_smul, norm_smul, (hT.1 hu).2, (hT.1 hw).2, mul_one, mul_one,
          Real.norm_of_nonneg ht.le, Real.norm_of_nonneg hs.le] at this
      subst hts
      exact smul_right_injective l.E ht.ne' (e.symm.trans e')
    rw [Finset.sum_congr rfl fun u hu => l.β_eq (hT.1 hu).2,
      ← measureReal_biUnion_finset hd hP, ← measureReal_union' ?_ (T.measurableSet_biUnion hP)
        (measure_ne_top _ _)]
    · refine real_mono_ae ?_
      filter_upwards [l.rays] with ω h hω
      rcases hω with hω | hω
      · obtain ⟨u, hu, hω⟩ := Set.mem_iUnion₂.1 hω
        obtain ⟨t, ht, e⟩ := l.mem_positive hω
        have hu' := hT.1 hu
        obtain ⟨s, hs, e'⟩ := (h (e ▸ smul_ne_zero ht.ne' (ne_zero_of_unit hu'.2))).1
        rw [e, smul_smul] at e'
        have h1 := l.on_ray hq hu'.1 hu'.2 (mul_pos hs ht) (e' ▸ l.C_mem ω)
        rw [h1, one_smul] at e'
        exact Set.mem_preimage.2 (e' ▸ hu)
      · exact hT.2 ⟨l.C_mem ω, hω.2⟩
    · refine Set.disjoint_left.2 fun ω hω h => ?_
      obtain ⟨u, hu, hω⟩ := Set.mem_iUnion₂.1 hω
      obtain ⟨t, ht, e⟩ := l.mem_positive hω
      exact smul_ne_zero ht.ne' (ne_zero_of_unit (hT.1 hu).2) (e.symm.trans h.1)
  rw [← Finset.mul_sum] at hlt
  nlinarith [mul_le_mul_of_nonneg_left hC hL.le, mul_le_mul_of_nonneg_left hF hL.le]

variable {l} {u : l.E}

/-- The lottery draws a leading location with positive probability. -/
theorem Leading.draw_pos (h : l.Leading u) (hq : 0 < l.q) (hL : 0 < l.L) : 0 < l.e u := by
  have h1 : 0 < l.β u :=
    (hq.trans_le (l.midpoint hq h.mem h.unit)).trans_le (le_add_of_nonneg_right measureReal_nonneg)
  have h2 : 0 ≤ l.θ u + l.z := add_nonneg measureReal_nonneg measureReal_nonneg
  exact pos_of_mul_pos_left ((mul_pos hL h1).trans_le h.lead) h2

/-- A voter with loss zero for a draw at `u` is at the midpoint. -/
theorem midpoint_of_loss_zero (h1 : ‖u‖ = 1) : ∀ᵐ ω ∂l.μ, l.b ω = u → l.S ω = 0 →
    l.v ω = (1/2 : ℝ) • u := by
  filter_upwards [l.equal, l.norm_v_le] with ω h hv hb hS
  refine eq_half h1 hv ?_
  rw [← hb, h.1, h.2.1, hS, norm_zero, add_zero]

/-- Lemma 7(a). -/
theorem Leading.negative (h : l.Leading u) (_hq : 0 < l.q) (hL : 0 < l.L) :
    l.L * l.θ u ≤ (1 - l.e u) * l.α u + (1 + l.L) * (l.ι u + l.z) := by
  have h0 := ne_zero_of_unit h.unit
  set A : Set l.E := {x | ∃ t : ℝ, 0 < t ∧ x = -(t • u)}
  have hA : (0 : l.E) ∉ A := by
    rintro ⟨t, ht, e⟩
    exact smul_ne_zero ht.ne' h0 (neg_eq_zero.1 e.symm)
  have hc := l.conserve A (measurableSet_neg_ray l.meas h0) hA
  have hC : l.θ u ≤ l.μ.real (l.C ⁻¹' A) := by
    refine real_mono_ae ?_
    filter_upwards [l.rays] with ω hr hω
    obtain ⟨t, ht, e⟩ := hω
    have hv : l.v ω ≠ 0 := fun h => hA ⟨t, ht, h.symm.trans e⟩
    obtain ⟨s, hs, e'⟩ := (hr hv).1
    exact ⟨s * t, mul_pos hs ht, by rw [e', e]; module⟩
  -- a label on the negative ray belongs to a voter at the origin or on the positive ray
  have back {x y : l.E} {s : ℝ} (hs : 0 ≤ s) (e : y = -(s • x)) (hy : y ∈ A) :
      ∃ t : ℝ, 0 < t ∧ x = t • u := by
    obtain ⟨t, ht, e'⟩ := hy
    have hs' : 0 < s := by
      refine hs.lt_of_ne' fun h => ?_
      rw [h, zero_smul, neg_zero] at e
      exact hA ⟨t, ht, e.symm.trans e'⟩
    refine ⟨s⁻¹ * t, by positivity, ?_⟩
    rw [mul_smul, ← neg_injective (e.symm.trans e'), inv_smul_smul₀ hs'.ne']
  have hF : l.μ.real (l.F ⁻¹' A) ≤ l.ι u + l.z := by
    refine (real_mono_ae ?_).trans (measureReal_union_le _ _)
    filter_upwards [l.rays, l.equal, l.norm_v_le] with ω hr he hv hω
    by_cases h' : l.v ω = 0
    · exact .inr h'
    obtain ⟨s, hs, e⟩ := (hr h').2.2
    obtain ⟨t, ht, e'⟩ := back hs e hω
    rcases l.positive_cases h.unit hv ht e' with h2 | h2
    · have hn : ‖l.v ω‖ = 1/2 := by rw [h2, norm_smul, h.unit]; norm_num
      have h3 : ‖l.F ω‖ = 0 :=
        le_antisymm (by linarith [l.radius _ (l.C_mem ω)]) (norm_nonneg _)
      exact absurd (norm_eq_zero.1 h3 ▸ hω) hA
    · exact .inl h2
  have hhalf : l.μ.real {ω | l.v ω ∈ ({x | x = (1/2 : ℝ) • u} : Set l.E) ∧
      l.b ω ∈ ({x | x = u}ᶜ : Set l.E)} = l.α u * (1 - l.e u) := by
    rw [l.indep_real (measurableSet_point l.meas _) (measurableSet_point l.meas u).compl]
    congr 1
    exact probReal_compl_eq_one_sub (l.hb (measurableSet_point l.meas u))
  have hS : l.μ.real (l.S ⁻¹' A) ≤ l.α u * (1 - l.e u) + (l.ι u + l.z) := by
    rw [← hhalf]
    refine (real_mono_ae ?_).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
    filter_upwards [l.rays, l.equal, l.norm_v_le] with ω hr he hv hω
    by_cases h' : l.v ω = 0
    · exact .inr (.inr h')
    obtain ⟨s, hs, e⟩ := (hr h').2.1
    obtain ⟨t, ht, e'⟩ := back hs e hω
    rcases l.positive_cases h.unit hv ht e' with h2 | h2
    · refine .inl ⟨h2, fun hb => ?_⟩
      have hb : l.b ω = u := hb
      have hn : ‖l.v ω - l.b ω‖ = ‖l.v ω‖ := by
        rw [hb, h2, norm_sub_rev]; congr 1; module
      have h3 : ‖l.S ω‖ = 0 := by linarith
      exact hA (norm_eq_zero.1 h3 ▸ hω)
    · exact .inr (.inl h2)
  nlinarith [mul_le_mul_of_nonneg_left hC hL.le, mul_le_mul_of_nonneg_left hF hL.le]

/-- Lemma 7(b). -/
theorem Leading.opposite (h : l.Leading u) (_hq : 0 < l.q) (hL : 0 < l.L) {N : Set l.E}
    (hN : MeasurableSet N) (hN' : MeasurableSet {x | -x ∈ N})
    (hs : ∀ t : ℝ, 0 < t → ∀ x ∈ N, t • x ∈ N) (ho : ∀ x ∈ N, ∀ t : ℝ, x ≠ t • u) :
    l.e u * l.μ.real {ω | -l.v ω ∈ N} ≤ l.L * (l.μ.real {ω | l.v ω ∈ N} + l.z) := by
  have h0 : (0 : l.E) ∉ N := fun h => ho 0 h 0 (zero_smul ℝ u).symm
  have hc := l.conserve N hN h0
  have hS : l.μ.real {ω | -l.v ω ∈ N} * l.e u ≤ l.μ.real (l.S ⁻¹' N) := by
    refine (l.indep_real hN' (measurableSet_point l.meas u)).symm.trans_le (real_mono_ae ?_)
    filter_upwards [l.rays, l.midpoint_of_loss_zero h.unit] with ω hr hm ⟨hω, hb⟩
    have hω : -l.v ω ∈ N := hω
    have hv : l.v ω ≠ 0 := fun h' => h0 (by rwa [h', neg_zero] at hω)
    obtain ⟨t, ht, e⟩ := (hr hv).2.1
    have ht' : 0 < t := by
      refine ht.lt_of_ne' fun h' => ho _ hω (-(1/2)) ?_
      rw [h', zero_smul, neg_zero] at e
      rw [hm hb e, neg_smul]
    rw [← smul_neg] at e
    exact Set.mem_preimage.2 (e ▸ hs t ht' _ hω)
  have hC : l.μ.real (l.C ⁻¹' N) ≤ l.μ.real {ω | l.v ω ∈ N} + l.z := by
    refine (real_mono_ae ?_).trans (measureReal_union_le _ _)
    filter_upwards [l.rays] with ω hr hω
    by_cases hv : l.v ω = 0
    · exact .inr hv
    obtain ⟨t, ht, e⟩ := (hr hv).1
    refine .inl ?_
    have := hs t⁻¹ (inv_pos.2 ht) _ hω
    rwa [e, inv_smul_smul₀ ht.ne'] at this
  have hF : 0 ≤ l.L * l.μ.real (l.F ⁻¹' N) := mul_nonneg hL.le measureReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hC hL.le]

/-- Equation (offaxis). -/
theorem Leading.off_axis (h : l.Leading u) (hq : 0 < l.q) (hL : 0 < l.L) :
    l.e u * l.χ u ≤ l.L * (l.χ u + l.z) := by
  have hneg {x : l.E} : (∀ t : ℝ, -x ≠ t • u) ↔ ∀ t : ℝ, x ≠ t • u := by
    constructor <;> intro hx t e <;> refine hx (-t) ?_
    · rw [e, neg_smul]
    · rw [neg_smul, ← e, neg_neg]
  have hN := measurableSet_off_axis l.meas (ne_zero_of_unit h.unit)
  have := h.opposite hq hL (N := {x | ∀ t : ℝ, x ≠ t • u}) hN
    (by convert hN using 1; ext x; exact hneg) ?_ fun x hx => hx
  · have e : {ω | -l.v ω ∈ {x : l.E | ∀ t : ℝ, x ≠ t • u}} = {ω | ∀ t : ℝ, l.v ω ≠ t • u} :=
      Set.ext fun ω => hneg
    rw [e] at this
    exact this
  · intro t ht x hx s e
    refine hx (t⁻¹ * s) ?_
    rw [mul_smul, ← e, inv_smul_smul₀ ht.ne']

/-- Lemma 7(c). -/
theorem Leading.off_positive (h : l.Leading u) (hq : 0 < l.q) (hL : 0 < l.L) (hc : 0 < l.χ u) :
    l.q ≤ l.θ u + l.χ u := by
  have h0 := ne_zero_of_unit h.unit
  -- a voter off the axis and a draw at `u` occur together with positive probability
  have hpos : 0 < l.μ.real {ω | l.v ω ∈ {x : l.E | ∀ t : ℝ, x ≠ t • u} ∧
      l.b ω ∈ {x : l.E | x = u}} := by
    rw [l.indep_real (measurableSet_off_axis l.meas h0) (measurableSet_point l.meas u)]
    exact mul_pos hc (h.draw_pos hq hL)
  obtain ⟨ω, ⟨hoff, hb⟩, hr, hm⟩ : ∃ ω, (l.v ω ∈ {x : l.E | ∀ t : ℝ, x ≠ t • u} ∧
      l.b ω ∈ {x : l.E | x = u}) ∧ (l.v ω ≠ 0 → (∃ t : ℝ, 0 < t ∧ l.C ω = t • l.v ω) ∧
      (∃ t : ℝ, 0 ≤ t ∧ l.S ω = -(t • l.v ω)) ∧ ∃ t : ℝ, 0 ≤ t ∧ l.F ω = -(t • l.v ω)) ∧
      (l.b ω = u → l.S ω = 0 → l.v ω = (1/2 : ℝ) • u) := by
    by_contra hno
    refine hpos.not_ge ((real_mono_ae (B := ∅) ?_).trans (by simp))
    filter_upwards [l.rays, l.midpoint_of_loss_zero h.unit] with ω hr hm hω
    exact hno ⟨ω, hω, hr, hm⟩
  have hv : l.v ω ≠ 0 := fun e => hoff 0 (e.trans (zero_smul ℝ u).symm)
  obtain ⟨⟨t, ht, eC⟩, ⟨s, hs, eS⟩, -⟩ := hr hv
  have hs' : 0 < s := by
    refine hs.lt_of_ne' fun h' => hoff _ (hm hb ?_)
    rw [eS, h', zero_smul, neg_zero]
  -- a candidate that the midpoint does not support has all its support elsewhere
  have key {i : l.E} (hi : i ∈ l.K) (hi0 : i ≠ 0) (hn : ¬ Supports ((1/2 : ℝ) • u) i) :
      l.q ≤ l.θ u + l.χ u := by
    refine (l.balance i hi 0 l.zero_mem hi0).trans
      ((real_mono_ae ?_).trans (measureReal_union_le _ _))
    filter_upwards [l.norm_v_le] with ω' hv' hω'
    have hω' : Supports (l.v ω') i := by
      change ‖l.v ω' - i‖ ≤ ‖l.v ω' - 0‖ at hω'
      rwa [sub_zero] at hω'
    by_cases hx : ∀ t : ℝ, l.v ω' ≠ t • u
    · exact .inr hx
    push Not at hx
    obtain ⟨r, e⟩ := hx
    refine .inl ?_
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · exact ⟨-r, by linarith, by rw [e]; module⟩
    · rw [e, zero_smul] at hω'
      exact absurd hω'.mem_cone (zero_notMem_cone hi0)
    · rw [e, norm_smul, h.unit, mul_one, Real.norm_of_nonneg hr.le] at hv'
      rw [e] at hω'
      have := hω'.scale (t := 1 / (2 * r)) (by rw [le_div_iff₀ (by positivity)]; linarith)
      refine absurd ?_ hn
      convert this using 1
      rw [smul_smul]; congr 1; field_simp
  by_cases hsup : Supports ((1/2 : ℝ) • u) (l.C ω)
  · refine key (l.S_mem ω) (eS ▸ neg_ne_zero.2 (smul_ne_zero hs'.ne' hv)) fun h' => ?_
    rw [eC] at hsup
    rw [eS] at h'
    exact Supports.not_opposite hv ht hs' ⟨hsup, h'⟩
  · exact key (l.C_mem ω) (eC ▸ smul_ne_zero ht.ne' hv) hsup

end Limit
end Voting
