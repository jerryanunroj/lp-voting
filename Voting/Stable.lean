import Voting.Embed
import Voting.StableTools

/-! Lemma 1 for `s ≤ r ≤ 2`, and Appendix A.1. For `s < r < 2` the paper uses independent
symmetric `r`-stable variables. Here normalized sums of `n` independent symmetric Pareto
variables take their place, and the closed cone `powers` allows the limit `n → ∞`. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Voting

variable {s r : ℝ} {d : ℕ}

/-- The linear combination with coefficients `y` of `d` normalized sums of `n` variables. -/
def stableSum (r : ℝ) (n : ℕ) (y : Fin d → ℝ) (ω : Fin d × Fin n → ℝ) : ℝ :=
  ∑ a, (n:ℝ) ^ (-1/r) * y a.1 * ω a

/-- The characteristic function of `stableSum r n y` at one. -/
def stableChar (r : ℝ) (n : ℕ) (y : Fin d → ℝ) : ℝ :=
  ∏ a : Fin d × Fin n, pareto r ((n:ℝ) ^ (-1/r) * y a.1)

theorem measurable_stableSum (n : ℕ) (y : Fin d → ℝ) : Measurable (stableSum r n y) := by
  unfold stableSum
  fun_prop

theorem stableSum_sub (n : ℕ) (y z : Fin d → ℝ) (ω : Fin d × Fin n → ℝ) :
    stableSum r n y ω - stableSum r n z ω = stableSum r n (fun l => y l - z l) ω := by
  rw [stableSum,stableSum,stableSum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem integral_cos_stableSum (hr : 0 < r) (n : ℕ) (y : Fin d → ℝ) (t : ℝ) :
    ∫ ω, Real.cos (stableSum r n y ω * t) ∂(Measure.pi fun _ => symPareto r)
      = stableChar r n fun l => t * y l := by
  rw [stableChar,← integral_cos_sum hr fun a : Fin d × Fin n => (n:ℝ) ^ (-1/r) * (t * y a.1)]
  refine integral_congr_ae (ae_of_all _ fun ω => congrArg Real.cos ?_)
  rw [stableSum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem continuous_stableChar (hr : 0 < r) (n : ℕ) (y : Fin d → ℝ) :
    Continuous fun t : ℝ => stableChar r n fun l => t * y l := by
  have := continuous_pareto hr
  unfold stableChar
  fun_prop

theorem abs_stableChar_le_one (hr : 0 < r) (n : ℕ) (y : Fin d → ℝ) : |stableChar r n y| ≤ 1 :=
  abs_prod_le_one _ _ fun _ => abs_pareto_le_one hr _

theorem one_sub_stableChar_le (hr : 0 < r) (h2 : r < 2) {n : ℕ} (hn : 0 < n) (y : Fin d → ℝ) :
    1 - stableChar r n y ≤ stableConst r * ∑ l, |y l| ^ r := by
  refine (one_sub_prod_le _ _ fun _ => abs_pareto_le_one hr _).trans ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  simp only
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← natCast_mul_scaled hr (y l) hn,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_sub_pareto_le hr h2 _) (Nat.cast_nonneg n)

theorem tendsto_stableChar (hr : 0 < r) (h2 : r < 2) (y : Fin d → ℝ) :
    Tendsto (fun n => stableChar r n y) atTop
      (𝓝 (Real.exp (-(stableConst r * ∑ l, |y l| ^ r)))) := by
  have h := tendsto_finsetProd Finset.univ fun (l : Fin d) _ => tendsto_pareto_pow hr h2 (y l)
  rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum] at h
  refine h.congr fun n => ?_
  rw [stableChar,Fintype.prod_prod_type]
  simp

theorem sum_abs_mul_rpow {t : ℝ} (ht : 0 < t) (y : Fin d → ℝ) :
    ∑ l, |t * y l| ^ r = t ^ r * ∑ l, |y l| ^ r := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [abs_mul,abs_of_pos ht,Real.mul_rpow ht.le (abs_nonneg _)]

theorem stableConst_pos (hr : 0 < r) (h2 : r < 2) : 0 < stableConst r :=
  mul_pos hr (powerConst_pos hr h2)

theorem one_sub_stableChar_le_mul (hr : 0 < r) (h2 : r < 2) {n : ℕ} (hn : 0 < n)
    (y : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    1 - stableChar r n (fun l => t * y l) ≤ stableConst r * (∑ l, |y l| ^ r) * t ^ r := by
  refine (one_sub_stableChar_le hr h2 hn _).trans_eq ?_
  rw [sum_abs_mul_rpow ht]
  ring

/-- Fubini's theorem for the integral formula of `|u|^s`. -/
theorem mean_power {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : 0 < s) (h2 : s < 2) {T : Ω → ℝ} (hT : Measurable T)
    (hi : IntegrableOn (fun t : ℝ => (1 - ∫ ω, Real.cos (T ω * t) ∂μ) * t ^ (-1-s)) (Ioi 0)) :
    Integrable (fun ω => |T ω| ^ s) μ ∧ powerConst s * ∫ ω, |T ω| ^ s ∂μ
      = ∫ t in Ioi (0:ℝ), (1 - ∫ ω, Real.cos (T ω * t) ∂μ) * t ^ (-1-s) := by
  have hc (t : ℝ) : Integrable (fun ω => Real.cos (T ω * t)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
      simpa using Real.abs_cos_le_one (T ω * t))
  have e (t : ℝ) : ∫ ω, (1 - Real.cos (T ω * t)) * t ^ (-1-s) ∂μ
      = (1 - ∫ ω, Real.cos (T ω * t) ∂μ) * t ^ (-1-s) := by
    rw [integral_mul_const,integral_sub (integrable_const _) (hc t)]
    simp
  have hF : Integrable (Function.uncurry fun (ω : Ω) (t : ℝ) =>
      (1 - Real.cos (T ω * t)) * t ^ (-1-s)) (μ.prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) =>
        (1 - Real.cos (T ω * t)) * t ^ (-1-s)) := by
      have := measurable_weight s
      unfold Function.uncurry
      fun_prop
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => ((integrable_const (1:ℝ)).sub (hc t)).mul_const (t ^ (-1-s)),?_⟩
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : (0:ℝ) < t := ht
    rw [← e t]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (one_sub_cos_nonneg _) (by positivity))).symm
  have h1 := hF.integral_prod_left
  have h2' := integral_integral_swap hF
  simp only [Function.uncurry_apply_pair,integral_cos hs] at h1
  simp only [integral_cos hs,e] at h2'
  rw [integral_const_mul] at h2'
  exact ⟨(integrable_const_mul_iff (powerConst_pos hs h2).ne'.isUnit _).1 h1,h2'⟩

/-- The moment of order `s` of an `r`-stable law, up to a factor. -/
def limitConst (s r : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), (1 - Real.exp (-(stableConst r * t ^ r))) * t ^ (-1-s)

theorem limitConst_pos (hs : 0 < s) (hr : s < r) (h2 : r < 2) : 0 < limitConst s r := by
  have hc := stableConst_pos (hs.trans hr) h2
  have h0 (t : ℝ) (ht : 0 < t) : 0 < 1 - Real.exp (-(stableConst r * t ^ r)) := by
    rw [sub_pos,Real.exp_lt_one_iff]
    have := Real.rpow_pos_of_pos ht r
    nlinarith [mul_pos hc this]
  refine integral_weight_pos ?_ (fun t ht => (h0 t ht).le) one_pos fun t ht => h0 t ht.1
  refine integrable_of_min hs hr hc.le (by fun_prop) (fun t ht => (h0 t ht).le)
    (fun t _ => by linarith [Real.exp_pos (-(stableConst r * t ^ r))]) fun t _ => ?_
  linarith [Real.add_one_le_exp (-(stableConst r * t ^ r))]

theorem integral_limit (hs : 0 < s) (hr : s < r) {S : ℝ} (hS : 0 ≤ S) :
    ∫ t in Ioi (0:ℝ), (1 - Real.exp (-(stableConst r * (t ^ r * S)))) * t ^ (-1-s)
      = S ^ (s/r) * limitConst s r := by
  have hr0 := hs.trans hr
  rcases hS.eq_or_lt with rfl | hS
  · simp [Real.zero_rpow (div_pos hs hr0).ne']
  have h := integral_scale (fun t => 1 - Real.exp (-(stableConst r * t ^ r))) s
    (Real.rpow_pos_of_pos hS (1/r))
  rw [← Real.rpow_mul hS.le,one_div_mul_eq_div] at h
  rw [limitConst,← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : (0:ℝ) < t := ht
  simp only [Real.mul_rpow (Real.rpow_nonneg hS.le _) ht.le,← Real.rpow_mul hS.le,
    one_div_mul_cancel hr0.ne',Real.rpow_one,mul_comm S]

theorem integrable_stableChar (hs : 0 < s) (hr : s < r) (h2 : r < 2) {n : ℕ} (hn : 0 < n)
    (y : Fin d → ℝ) :
    IntegrableOn (fun t : ℝ => (1 - stableChar r n fun l => t * y l) * t ^ (-1-s)) (Ioi 0) := by
  have hr0 := hs.trans hr
  have hc := stableConst_pos hr0 h2
  refine integrable_of_min hs hr (C := stableConst r * ∑ l, |y l| ^ r) (by positivity)
    (continuous_const.sub (continuous_stableChar hr0 n y)).measurable (fun t _ => ?_)
    (fun t _ => ?_) fun t ht => one_sub_stableChar_le_mul hr0 h2 hn y ht
  · linarith [(abs_le.1 (abs_stableChar_le_one hr0 n fun l => t * y l)).2]
  · linarith [(abs_le.1 (abs_stableChar_le_one hr0 n fun l => t * y l)).1]

/-- The powers of `stableSum` are integrable, with the mean given by `stableChar`. -/
theorem mean_stableSum (hs : 0 < s) (hr : s < r) (h2 : r < 2) {n : ℕ} (hn : 0 < n)
    (y : Fin d → ℝ) :
    Integrable (fun ω => |stableSum r n y ω| ^ s) (Measure.pi fun _ => symPareto r) ∧
    powerConst s * ∫ ω, |stableSum r n y ω| ^ s ∂(Measure.pi fun _ => symPareto r)
      = ∫ t in Ioi (0:ℝ), (1 - stableChar r n fun l => t * y l) * t ^ (-1-s) := by
  have hr0 := hs.trans hr
  have := isProbabilityMeasure_symPareto hr0
  have h := mean_power (Measure.pi fun _ : Fin d × Fin n => symPareto r) hs (hr.trans h2)
    (measurable_stableSum (r := r) n y)
  simp only [integral_cos_stableSum hr0] at h
  exact h (integrable_stableChar hs hr h2 hn y)

/-- The means converge to a multiple of the `s`-th power of the `ℓ_r` norm. -/
theorem tendsto_mean_stableSum (hs : 0 < s) (hr : s < r) (h2 : r < 2) (y : Fin d → ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, |stableSum r n y ω| ^ s
        ∂(Measure.pi fun _ : Fin d × Fin n => symPareto r)) atTop
      (𝓝 ((powerConst s)⁻¹ * ((∑ l, |y l| ^ r) ^ (s/r) * limitConst s r))) := by
  have hr0 := hs.trans hr
  have hc := stableConst_pos hr0 h2
  have hK := powerConst_pos hs (hr.trans h2)
  have hS : 0 ≤ ∑ l, |y l| ^ r := by positivity
  rw [← integral_limit hs hr hS]
  have h : Tendsto (fun n : ℕ => ∫ t in Ioi (0:ℝ),
      (1 - stableChar r n fun l => t * y l) * t ^ (-1-s)) atTop
      (𝓝 (∫ t in Ioi (0:ℝ),
        (1 - Real.exp (-(stableConst r * (t ^ r * ∑ l, |y l| ^ r)))) * t ^ (-1-s))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable_min hs hr (stableConst r * ∑ l, |y l| ^ r) (by positivity)) ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (integrable_stableChar hs hr h2 hn y).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht : (0:ℝ) < t := ht
      have ha := abs_le.1 (abs_stableChar_le_one hr0 n fun l => t * y l)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (by positivity))]
      gcongr
      exact le_min (by linarith) (one_sub_stableChar_le_mul hr0 h2 hn y ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← sum_abs_mul_rpow ht]
      exact ((tendsto_stableChar hr0 h2 _).const_sub 1).mul_const _
  refine (h.const_mul (powerConst s)⁻¹).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← (mean_stableSum hs hr h2 hn y).2,inv_mul_cancel_left₀ hK.ne']

/-- The `s`-th powers of the `ℓ_r` distances lie in the cone of `ℓ_s`. -/
theorem dist_mem_powers (hs : 1 ≤ s) (hr : s < r) (h2 : r < 2) {N : ℕ} (x : Fin N → Space r d) :
    (fun i j => dist (x i) (x j) ^ s) ∈ powers s N := by
  have hs0 : 0 < s := by linarith
  have hr0 := hs0.trans hr
  have hK := powerConst_pos hs0 (hr.trans h2)
  have hL := limitConst_pos hs0 hr h2
  have := isProbabilityMeasure_symPareto hr0
  have hlim : (fun i j => (powerConst s)⁻¹ *
      ((∑ l, |x i l - x j l| ^ r) ^ (s/r) * limitConst s r)) ∈ powers s N := by
    refine (powers_closed hs).mem_of_tendsto (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2
      fun j => tendsto_mean_stableSum hs0 hr h2 fun l => x i l - x j l) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := powers_mean hs (Measure.pi fun _ : Fin d × Fin n => symPareto r)
      (fun ω i => stableSum r n (x i) ω) fun i j => by
        simp only [stableSum_sub]
        exact (mean_stableSum hs0 hr h2 hn _).1
    simpa only [stableSum_sub] using h
  have h := powers_smul hs hlim (c := powerConst s * (limitConst s r)⁻¹) (by positivity)
  convert h using 3 with i j
  rw [Space.dist_eq (hs.trans hr.le),← Real.rpow_mul (by positivity),one_div_mul_eq_div]
  field_simp

/-- Lemma 1, second statement: every `N` points of `ℓ_r` embed into `ℓ_s` when
`1 ≤ s ≤ r ≤ 2`. -/
theorem embed_between {s r : ℝ} (hs : 1 ≤ s) (hr : s ≤ r) (h2 : r ≤ 2) {N d : ℕ}
    (x : Fin N → Space r d) :
    ∃ y : Fin N → Space s (N*(N-1)/2), ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  rcases hr.eq_or_lt with rfl | hr
  · exact embed_same hs x
  rcases h2.eq_or_lt with rfl | h2
  · exact embed_two hs x
  obtain ⟨y,hy⟩ := powers_dimension hs (dist_mem_powers hs hr h2 x)
  exact ⟨y,fun i j => (Real.rpow_left_inj dist_nonneg dist_nonneg (by linarith)).1 (hy i j)⟩

end Voting
