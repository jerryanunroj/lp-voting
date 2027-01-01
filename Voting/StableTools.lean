import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Pareto

/-! Tools for Appendix A.1. The powers `|u|^s` with `0 < s < 2` are integrals of
`1 - cos (u t)` against `t^(-1-s)`. Normalized sums of independent symmetric Pareto
variables with exponent `r < 2` replace the symmetric `r`-stable laws of the paper. -/
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
namespace Voting

/-! ### Integrals against `t^(-1-s)` -/

theorem measurable_weight (s : ℝ) : Measurable fun t : ℝ => t ^ (-1-s) :=
  measurable_id.pow_const _

/-- The function `min 2 (C t^r)` is integrable against `t^(-1-s)` when `0 < s < r`. -/
theorem integrable_min {s r : ℝ} (hs : 0 < s) (hr : s < r) (C : ℝ) (hC : 0 ≤ C) :
    IntegrableOn (fun t : ℝ => min 2 (C * t ^ r) * t ^ (-1-s)) (Ioi 0) := by
  have hm : Measurable fun t : ℝ => min 2 (C * t ^ r) * t ^ (-1-s) :=
    (measurable_const.min ((measurable_id.pow_const r).const_mul C)).mul (measurable_weight s)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun t : ℝ => C * t ^ (r-1-s)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h0 : 0 < t := ht.1
    have e : C * t ^ (r-1-s) = C * t ^ r * t ^ (-1-s) := by
      rw [mul_assoc,← Real.rpow_add h0]; ring_nf
    rw [Real.norm_of_nonneg (by positivity),e]
    gcongr
    exact min_le_right _ _
  · have h : IntegrableOn (fun t : ℝ => 2 * t ^ (-1-s)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h0 : (0:ℝ) < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact min_le_left _ _

/-- Domination by `min 2 (C t^r)` gives integrability against `t^(-1-s)`. -/
theorem integrable_of_min {s r : ℝ} (hs : 0 < s) (hr : s < r) {C : ℝ} (hC : 0 ≤ C)
    {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ t, 0 < t → 0 ≤ f t)
    (h2 : ∀ t, 0 < t → f t ≤ 2) (h : ∀ t, 0 < t → f t ≤ C * t ^ r) :
    IntegrableOn (fun t : ℝ => f t * t ^ (-1-s)) (Ioi 0) := by
  refine Integrable.mono' (integrable_min hs hr C hC)
    (hf.mul (measurable_weight s)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : (0:ℝ) < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (h0 t ht) (by positivity))]
  gcongr
  exact le_min (h2 t ht) (h t ht)

/-- The substitution `t ↦ b t`. -/
theorem integral_scale (f : ℝ → ℝ) (s : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0:ℝ), f (b * t) * t ^ (-1-s) = b ^ s * ∫ t in Ioi (0:ℝ), f t * t ^ (-1-s) := by
  have h := integral_comp_mul_left_Ioi (fun t => f t * t ^ (-1-s)) 0 hb
  rw [mul_zero,smul_eq_mul] at h
  have e : ∫ t in Ioi (0:ℝ), f (b * t) * (b * t) ^ (-1-s)
      = b ^ (-1-s) * ∫ t in Ioi (0:ℝ), f (b * t) * t ^ (-1-s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : (0:ℝ) < t := ht
    simp only [Real.mul_rpow hb.le ht.le]
    ring
  rw [e] at h
  have e1 : b ^ s * b ^ (-1-s) = b⁻¹ := by
    rw [← Real.rpow_add hb,← Real.rpow_neg_one]; ring_nf
  have e2 : b ^ s * b * b ^ (-1-s) = 1 := by
    rw [mul_right_comm,e1,inv_mul_cancel₀ hb.ne']
  calc _ = b ^ s * b * (b ^ (-1-s) * ∫ t in Ioi (0:ℝ), f (b * t) * t ^ (-1-s)) := by
        rw [← mul_assoc,e2,one_mul]
    _ = _ := by rw [h]; field_simp

/-- An integral of a positive function against `t^(-1-s)` is positive. -/
theorem integral_weight_pos {f : ℝ → ℝ} {s : ℝ}
    (hi : IntegrableOn (fun t : ℝ => f t * t ^ (-1-s)) (Ioi 0)) (h0 : ∀ t, 0 < t → 0 ≤ f t)
    {b : ℝ} (hb : 0 < b) (h : ∀ t ∈ Ioo 0 b, 0 < f t) :
    0 < ∫ t in Ioi (0:ℝ), f t * t ^ (-1-s) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t : ℝ => f t * t ^ (-1-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : (0:ℝ) < t := ht
    exact mul_nonneg (h0 t ht) (by positivity)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  refine lt_of_lt_of_le (b := volume (Ioo 0 b)) (by simp [hb]) (measure_mono fun t ht => ?_)
  exact ⟨(mul_pos (h t ht) (Real.rpow_pos_of_pos ht.1 _)).ne',ht.1⟩

/-! ### The powers `|u|^s` -/

theorem one_sub_cos_le_two (x : ℝ) : 1 - Real.cos x ≤ 2 := by
  linarith [Real.neg_one_le_cos x]
theorem one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
theorem one_sub_cos_le_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem integrable_cos {s : ℝ} (hs : 0 < s) (h2 : s < 2) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (1 - Real.cos (u * t)) * t ^ (-1-s)) (Ioi 0) := by
  refine integrable_of_min hs h2 (C := u ^ 2 / 2) (by positivity) (by fun_prop)
    (fun t _ => one_sub_cos_nonneg _) (fun t _ => one_sub_cos_le_two _) fun t _ => ?_
  rw [Real.rpow_two]
  exact (one_sub_cos_le_sq _).trans_eq (by ring)

/-- The constant in the integral formula for `|u|^s`. -/
def powerConst (s : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), (1 - Real.cos t) * t ^ (-1-s)

theorem powerConst_pos {s : ℝ} (hs : 0 < s) (h2 : s < 2) : 0 < powerConst s := by
  refine integral_weight_pos (b := 1) (by simpa using integrable_cos hs h2 1)
    (fun t _ => one_sub_cos_nonneg _) one_pos fun t ht => ?_
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl
    (by linarith [ht.2,Real.two_le_pi]) ht.1
  rw [Real.cos_zero] at h
  linarith

/-- The integral formula for `|u|^s`. -/
theorem integral_cos {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ∫ t in Ioi (0:ℝ), (1 - Real.cos (u * t)) * t ^ (-1-s) = powerConst s * |u| ^ s := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow hs.ne']
  have h := integral_scale (fun t => 1 - Real.cos t) s (abs_pos.2 hu)
  rw [mul_comm,powerConst,← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : (0:ℝ) < t := ht
  have e : |u| * t = |u * t| := by rw [abs_mul,abs_of_pos ht]
  simp only [e,Real.cos_abs]

/-! ### Symmetric Pareto variables -/

/-- The mean of `cos (u x)` under the Pareto law with exponent `r` on `x ≥ 1`. -/
def pareto (r u : ℝ) : ℝ := ∫ x, Real.cos (u * x) ∂(paretoMeasure 1 r)

theorem one_sub_pareto {r : ℝ} (hr : 0 < r) (u : ℝ) :
    1 - pareto r u = r * ∫ x in Ioi (1:ℝ), (1 - Real.cos (u * x)) * x ^ (-1-r) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  have hi : Integrable (fun x => Real.cos (u * x)) (paretoMeasure 1 r) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      simpa using Real.abs_cos_le_one (u * x))
  have h : 1 - pareto r u = ∫ x, (1 - Real.cos (u * x)) ∂(paretoMeasure 1 r) := by
    rw [integral_sub (integrable_const _) hi]; simp [pareto]
  have hm : Measurable (paretoPDF 1 r) := (measurable_paretoPDFReal 1 r).ennreal_ofReal
  rw [h,paretoMeasure,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul,← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  congr 1
  ext x
  rw [paretoPDF,ENNReal.toReal_ofReal (paretoPDFReal_nonneg zero_le_one hr.le x),paretoPDFReal]
  by_cases hx : 1 ≤ x
  · rw [indicator_of_mem (mem_Ici.2 hx),ite_eq_left hx,smul_eq_mul,Real.one_rpow]
    ring_nf
  · rw [indicator_of_notMem (by simpa using hx),ite_eq_right hx,zero_smul]

/-- The limit constant of `n (1 - pareto r (n^(-1/r) u))`. -/
def stableConst (r : ℝ) : ℝ := r * powerConst r

theorem one_sub_pareto_split {r : ℝ} (hr : 0 < r) (h2 : r < 2) (u : ℝ) :
    1 - pareto r u = stableConst r * |u| ^ r
      - r * ∫ x in Ioc (0:ℝ) 1, (1 - Real.cos (u * x)) * x ^ (-1-r) := by
  have hi := integrable_cos hr h2 u
  have h := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := 1)) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),integral_cos hr] at h
  rw [one_sub_pareto hr,stableConst,mul_assoc,h]
  ring

theorem one_sub_pareto_le {r : ℝ} (hr : 0 < r) (h2 : r < 2) (u : ℝ) :
    1 - pareto r u ≤ stableConst r * |u| ^ r := by
  rw [one_sub_pareto_split hr h2]
  have : 0 ≤ ∫ x in Ioc (0:ℝ) 1, (1 - Real.cos (u * x)) * x ^ (-1-r) :=
    setIntegral_nonneg measurableSet_Ioc fun x hx =>
      mul_nonneg (one_sub_cos_nonneg _) (Real.rpow_nonneg hx.1.le _)
  linarith [mul_nonneg hr.le this]

theorem le_one_sub_pareto {r : ℝ} (hr : 0 < r) (h2 : r < 2) (u : ℝ) :
    stableConst r * |u| ^ r - r / (2 * (2 - r)) * u ^ 2 ≤ 1 - pareto r u := by
  rw [one_sub_pareto_split hr h2]
  have hj : IntegrableOn (fun x : ℝ => u ^ 2 / 2 * x ^ (1-r)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h : ∫ x in Ioc (0:ℝ) 1, (1 - Real.cos (u * x)) * x ^ (-1-r)
      ≤ ∫ x in Ioc (0:ℝ) 1, u ^ 2 / 2 * x ^ (1-r) := by
    refine setIntegral_mono_on ((integrable_cos hr h2 u).mono_set Ioc_subset_Ioi_self) hj
      measurableSet_Ioc fun x hx => ?_
    have e : x ^ (1-r) = x ^ 2 * x ^ (-1-r) := by
      rw [← Real.rpow_two,← Real.rpow_add hx.1]; ring_nf
    rw [e]
    calc _ ≤ (u * x) ^ 2 / 2 * x ^ (-1-r) :=
          mul_le_mul_of_nonneg_right (one_sub_cos_le_sq _) (Real.rpow_nonneg hx.1.le _)
      _ = _ := by ring
  have e : ∫ x in Ioc (0:ℝ) 1, u ^ 2 / 2 * x ^ (1-r) = u ^ 2 / 2 * (1 / (2 - r)) := by
    rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)),Real.one_rpow,Real.zero_rpow (by linarith)]
    ring_nf
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h hr.le
  have e' : r * (u ^ 2 / 2 * (1 / (2 - r))) = r / (2 * (2 - r)) * u ^ 2 := by
    have : 2 - r ≠ 0 := by linarith
    field_simp
  linarith

theorem abs_pareto_le_one {r : ℝ} (hr : 0 < r) (u : ℝ) : |pareto r u| ≤ 1 := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  have h := norm_integral_le_of_norm_le_const (μ := paretoMeasure 1 r) (C := 1)
    (f := fun x => Real.cos (u * x)) (ae_of_all _ fun x => by
      simpa using Real.abs_cos_le_one (u * x))
  simpa [pareto] using h

theorem continuous_pareto {r : ℝ} (hr : 0 < r) : Continuous (pareto r) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  refine continuous_of_dominated (bound := fun _ => 1) (fun u => by fun_prop)
    (fun u => ae_of_all _ fun x => ?_) (integrable_const _) (ae_of_all _ fun x => by fun_prop)
  simpa using Real.abs_cos_le_one (u * x)

theorem natCast_mul_scaled {r : ℝ} (hr : 0 < r) (u : ℝ) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * |(n:ℝ) ^ (-1/r) * u| ^ r = |u| ^ r := by
  have hn : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_mul,abs_of_pos (by positivity),Real.mul_rpow (by positivity) (abs_nonneg u),
    ← Real.rpow_mul hn.le,div_mul_cancel₀ _ hr.ne',Real.rpow_neg_one,← mul_assoc,
    mul_inv_cancel₀ hn.ne',one_mul]

/-- The powers of the characteristic function converge to that of an `r`-stable law. -/
theorem tendsto_pareto_pow {r : ℝ} (hr : 0 < r) (h2 : r < 2) (u : ℝ) :
    Tendsto (fun n : ℕ => pareto r ((n:ℝ) ^ (-1/r) * u) ^ n) atTop
      (𝓝 (Real.exp (-(stableConst r * |u| ^ r)))) := by
  have key : Tendsto (fun n : ℕ => (n:ℝ) * (1 - pareto r ((n:ℝ) ^ (-1/r) * u))) atTop
      (𝓝 (stableConst r * |u| ^ r)) := by
    have hz : Tendsto (fun n : ℕ => stableConst r * |u| ^ r
        - r / (2 * (2 - r)) * u ^ 2 * (n:ℝ) ^ (-(2/r-1))) atTop (𝓝 (stableConst r * |u| ^ r)) := by
      have h : 0 < 2/r-1 := by rw [sub_pos,lt_div_iff₀ hr]; linarith
      simpa using ((tendsto_rpow_neg_atTop h).comp tendsto_natCast_atTop_atTop).const_mul
        (r / (2 * (2 - r)) * u ^ 2) |>.const_sub (stableConst r * |u| ^ r)
    have e2 (n : ℕ) (hn : 0 < n) :
        (n:ℝ) * ((n:ℝ) ^ (-1/r) * u) ^ 2 = u ^ 2 * (n:ℝ) ^ (-(2/r-1)) := by
      have hn : (0:ℝ) < n := by exact_mod_cast hn
      have : (n:ℝ) ^ (-(2/r-1)) = n * ((n:ℝ) ^ (-1/r)) ^ 2 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
        nth_rw 2 [← Real.rpow_one (n:ℝ)]
        rw [← Real.rpow_add hn]
        congr 1; push_cast; ring
      rw [this]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h := mul_le_mul_of_nonneg_left (le_one_sub_pareto hr h2 ((n:ℝ) ^ (-1/r) * u))
        (Nat.cast_nonneg (α := ℝ) n)
      calc _ = stableConst r * ((n:ℝ) * |(n:ℝ) ^ (-1/r) * u| ^ r)
            - r / (2 * (2 - r)) * ((n:ℝ) * ((n:ℝ) ^ (-1/r) * u) ^ 2) := by
              rw [natCast_mul_scaled hr u hn,e2 n hn]; ring
        _ ≤ _ := by linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have h := mul_le_mul_of_nonneg_left (one_sub_pareto_le hr h2 ((n:ℝ) ^ (-1/r) * u))
        (Nat.cast_nonneg (α := ℝ) n)
      calc _ ≤ _ := h
        _ = stableConst r * ((n:ℝ) * |(n:ℝ) ^ (-1/r) * u| ^ r) := by ring
        _ = _ := by rw [natCast_mul_scaled hr u hn]
  have := Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => -(1 - pareto r ((n:ℝ) ^ (-1/r) * u))) (t := -(stableConst r * |u| ^ r)) (by
      simpa only [mul_neg] using key.neg)
  simpa using this

/-- The symmetric law with density `(r/2) |x|^(-1-r)` on `|x| ≥ 1`. -/
def symPareto (r : ℝ) : Measure ℝ :=
  (2:ENNReal)⁻¹ • (paretoMeasure 1 r + (paretoMeasure 1 r).map Neg.neg)

theorem isProbabilityMeasure_symPareto {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (symPareto r) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  have := (Measure.isProbabilityMeasure_map_iff (μ := paretoMeasure 1 r)
    (measurable_neg (G := ℝ)).aemeasurable).2 inferInstance
  constructor
  rw [symPareto,smul_apply,add_apply,measure_univ,measure_univ,smul_eq_mul,
    one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- The characteristic function of the symmetric law is real. -/
theorem integral_exp_symPareto {r : ℝ} (hr : 0 < r) (u : ℝ) :
    ∫ x, Complex.exp ((u * x : ℝ) * Complex.I) ∂(symPareto r) = (pareto r u : ℂ) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  have := (Measure.isProbabilityMeasure_map_iff (μ := paretoMeasure 1 r)
    (measurable_neg (G := ℝ)).aemeasurable).2 inferInstance
  have hi (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
      Integrable (fun x : ℝ => Complex.exp ((v * x : ℝ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])
  rw [symPareto,integral_smul_measure,integral_add_measure (hi _ u) (hi _ u),
    integral_map measurable_neg.aemeasurable (by fun_prop),
    ← integral_add (hi _ u) (by simpa using hi (paretoMeasure 1 r) (-u)),pareto,
    ← integral_complex_ofReal,ENNReal.toReal_inv,ENNReal.toReal_ofNat,← integral_smul]
  congr 1
  ext x
  push_cast
  rw [Complex.cos,Complex.real_smul]
  push_cast
  ring_nf

/-- Independence: the characteristic function of a linear combination. -/
theorem integral_cos_sum {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r) (b : ι → ℝ) :
    ∫ ω : ι → ℝ, Real.cos (∑ a, b a * ω a) ∂(Measure.pi fun _ => symPareto r)
      = ∏ a, pareto r (b a) := by
  have := isProbabilityMeasure_symPareto hr
  have h := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : ι => symPareto r)
    fun a x => Complex.exp ((b a * x : ℝ) * Complex.I)
  simp_rw [integral_exp_symPareto hr,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum]
    at h
  have hi : Integrable (fun ω : ι → ℝ => Complex.exp ((∑ a, b a * ω a : ℝ) * Complex.I))
      (Measure.pi fun _ => symPareto r) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  have h' := congrArg Complex.re h
  rw [← Complex.ofReal_prod,Complex.ofReal_re] at h'
  rw [← h']
  refine Eq.trans ?_ (integral_re hi)
  exact integral_congr_ae (ae_of_all _ fun ω => (Complex.exp_ofReal_mul_I_re _).symm)

theorem abs_prod_le_one {ι : Type} (A : Finset ι) (p : ι → ℝ) (h : ∀ a, |p a| ≤ 1) :
    |∏ a ∈ A, p a| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun a _ => h a

theorem one_sub_prod_le {ι : Type} (A : Finset ι) (p : ι → ℝ) (h : ∀ a, |p a| ≤ 1) :
    1 - ∏ a ∈ A, p a ≤ ∑ a ∈ A, (1 - p a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have h1 := (abs_le.1 (h a)).2
    have h2 := (abs_le.1 (abs_prod_le_one A p h)).2
    nlinarith

end Voting
