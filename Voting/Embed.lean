import Voting.LpSpace
import Voting.ConeCaratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.MetricSpace.Sequences

/-! Lemma 1, first statement and the case `q = 2`, and Appendix A.1. The `s`-th powers
of the distances of `N` points in `ℓ_s` form a closed convex cone. -/
noncomputable section
open MeasureTheory
namespace Voting

/-- The `s`-th powers of the distances of `N` points of `ℓ_s^d` for some `d`. -/
def powers (s : ℝ) (N : ℕ) : Set (Fin N → Fin N → ℝ) :=
  {M | ∃ (d : ℕ) (x : Fin N → Space s d), ∀ i j, dist (x i) (x j) ^ s = M i j}

variable {s : ℝ} {N : ℕ}

/-- Carathéodory's theorem bounds the number of coordinates. -/
theorem powers_dimension (hs : 1 ≤ s) {M : Fin N → Fin N → ℝ} (hM : M ∈ powers s N) :
    ∃ y : Fin N → Space s (N*(N-1)/2), ∀ i j, dist (y i) (y j) ^ s = M i j := by
  classical
  obtain ⟨d,x,hx⟩ := hM
  -- One entry for each unordered pair of distinct points.
  let f (k : Fin d) (z : {z : Sym2 (Fin N) // ¬ z.IsDiag}) : ℝ :=
    z.1.lift ⟨fun i j => |x i k - x j k| ^ s,fun i j => by simp only [abs_sub_comm]⟩
  obtain ⟨t,-,hc,u,hu,h⟩ := cone_caratheodory f Finset.univ (fun _ => 1) (by simp)
  have hf : Module.finrank ℝ ({z : Sym2 (Fin N) // ¬ z.IsDiag} → ℝ) = N*(N-1)/2 := by
    rw [Module.finrank_fintype_fun_eq_card,Sym2.card_subtype_not_diag,Fintype.card_fin,
      Nat.choose_two_right]
  rw [hf] at hc
  obtain ⟨e⟩ : Nonempty (t ↪ Fin (N*(N-1)/2)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let c (i : Fin N) (a : t) : ℝ := u a ^ (1/s) * x i a
  refine ⟨fun i => WithLp.toLp _ (Function.extend e (c i) 0),fun i j => ?_⟩
  have h0 : s ≠ 0 := by linarith
  have hy : dist (WithLp.toLp (expo s) (Function.extend e (c i) 0) : Space s (N*(N-1)/2))
      (WithLp.toLp (expo s) (Function.extend e (c j) 0)) ^ s
      = ∑ a : t, u a * |x i a - x j a| ^ s := by
    rw [Space.dist_rpow hs]
    refine (Fintype.sum_of_injective e e.injective _ _ (fun k hk => ?_) fun a => ?_).symm
    · simp only [Function.extend_apply' _ _ _ hk]
      simp [h0]
    · simp only [e.injective.extend_apply]
      simp only [c,← mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg (hu a a.2) _)]
      rw [Real.mul_rpow (Real.rpow_nonneg (hu a a.2) _) (abs_nonneg _),
        ← Real.rpow_mul (hu a a.2),one_div_mul_cancel h0,Real.rpow_one]
  rw [hy,← hx i j,Space.dist_rpow hs]
  rcases eq_or_ne i j with rfl | hij
  · simp [h0]
  have := congrFun h ⟨s(i,j),by simpa using hij⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one_mul,f,Sym2.lift_mk] at this
  rw [Finset.sum_coe_sort t (fun a => u a * |x i a - x j a| ^ s),this]

theorem powers_closed (hs : 1 ≤ s) : IsClosed (powers s N) := by
  have h0 : 0 < s := by linarith
  cases N with
  | zero =>
    convert isClosed_univ
    exact Set.eq_univ_of_forall fun M => ⟨0,fun _ => 0,fun i => i.elim0⟩
  | succ n =>
  refine IsSeqClosed.isClosed fun M L hM hL => ?_
  choose y hy using fun k => powers_dimension hs (hM k)
  -- Translate the first point to the origin.
  let z (k : ℕ) (i : Fin (n+1)) := y k i - y k 0
  have hz (k i j) : dist (z k i) (z k j) ^ s = M k i j := by
    simp only [z,dist_sub_right,hy]
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto M hL).exists_norm_le
  have hb (k) : z k ∈ Metric.closedBall (0 : Fin (n+1) → Space s ((n+1)*(n+1-1)/2))
      (C ^ (1/s)) := by
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (M k) ⟨k,rfl⟩)
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 : ‖z k i‖ ^ s = M k i 0 := by rw [← hz,dist_eq_norm]; simp [z]
    have h2 : M k i 0 ≤ C := (Real.le_norm_self _).trans
      ((norm_le_pi_norm (M k i) 0).trans ((norm_le_pi_norm (M k) i).trans (hC _ ⟨k,rfl⟩)))
    rw [one_div,Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hC0 h0,h1]
    exact h2
  obtain ⟨a,-,φ,hφ,ha⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hb
  refine ⟨_,a,fun i j => tendsto_nhds_unique ?_
    (((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hL) i)) j).comp hφ.tendsto_atTop)⟩
  have hd := ((tendsto_pi_nhds.mp ha i).dist (tendsto_pi_nhds.mp ha j)).rpow_const
    (p := s) (Or.inr h0.le)
  exact hd.congr fun k => hz (φ k) i j

theorem powers_smul (hs : 1 ≤ s) {M : Fin N → Fin N → ℝ} (hM : M ∈ powers s N) {c : ℝ}
    (hc : 0 ≤ c) : (fun i j => c * M i j) ∈ powers s N := by
  obtain ⟨d,x,hx⟩ := hM
  refine ⟨d,fun i => c ^ (1/s) • x i,fun i j => ?_⟩
  rw [dist_smul₀,Real.norm_of_nonneg (Real.rpow_nonneg hc _),
    Real.mul_rpow (Real.rpow_nonneg hc _) dist_nonneg,← Real.rpow_mul hc,
    one_div_mul_cancel (by linarith),Real.rpow_one,hx]

theorem powers_add (hs : 1 ≤ s) {M L : Fin N → Fin N → ℝ} (hM : M ∈ powers s N)
    (hL : L ∈ powers s N) : M + L ∈ powers s N := by
  obtain ⟨d,x,hx⟩ := hM
  obtain ⟨e,y,hy⟩ := hL
  refine ⟨d+e,fun i => WithLp.toLp _ (Fin.append (x i).ofLp (y i).ofLp),fun i j => ?_⟩
  rw [Space.dist_rpow hs,Fin.sum_univ_add,Pi.add_apply,Pi.add_apply,← hx,← hy,
    Space.dist_rpow hs,Space.dist_rpow hs]
  simp

theorem powers_convex (hs : 1 ≤ s) : Convex ℝ (powers s N) :=
  fun _ hM _ hL _ _ ha hb _ => powers_add hs (powers_smul hs hM ha) (powers_smul hs hL hb)

/-- The mean of the powers `|t_i - t_j|^s` for random reals `t_1,...,t_N`. -/
theorem powers_mean (hs : 1 ≤ s) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Ω → Fin N → ℝ)
    (h : ∀ i j, Integrable (fun ω => |T ω i - T ω j| ^ s) μ) :
    (fun i j => ∫ ω, |T ω i - T ω j| ^ s ∂μ) ∈ powers s N := by
  have hi : Integrable (fun ω i j => |T ω i - T ω j| ^ s) μ :=
    Integrable.of_eval fun i => Integrable.of_eval fun j => h i j
  have hm := (powers_convex hs).integral_mem (powers_closed hs) (f := fun ω i j =>
    |T ω i - T ω j| ^ s) (μ := μ) (.of_forall fun ω =>
      ⟨1,fun i => WithLp.toLp _ fun _ => T ω i,fun i j => by simp [Space.dist_rpow hs]⟩) hi
  convert hm using 1
  ext i j
  rw [eval_integral (fun i => Integrable.of_eval fun j => h i j),eval_integral (h i)]

/-- Points whose distances have their `s`-th powers in the cone embed in `ℓ_s`. -/
theorem embed_of_powers (hs : 1 ≤ s) {X : Type*} [PseudoMetricSpace X] (x : Fin N → X)
    (h : (fun i j => dist (x i) (x j) ^ s) ∈ powers s N) :
    ∃ y : Fin N → Space s (N*(N-1)/2), ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  obtain ⟨y,hy⟩ := powers_dimension hs h
  exact ⟨y,fun i j => (Real.rpow_left_inj dist_nonneg dist_nonneg (by linarith)).mp (hy i j)⟩

/-- Lemma 1, first statement. -/
theorem embed_same (hs : 1 ≤ s) {d : ℕ} (x : Fin N → Space s d) :
    ∃ y : Fin N → Space s (N*(N-1)/2), ∀ i j, dist (y i) (y j) = dist (x i) (x j) :=
  embed_of_powers hs x ⟨d,x,fun _ _ => rfl⟩

section Rotation
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open scoped RealInnerProductSpace

theorem ball_integrable (hs : 1 ≤ s) (y : E) :
    IntegrableOn (fun x : E => |⟪y,x⟫| ^ s) (Metric.ball 0 1) := by
  have hc : Continuous fun x : E => |⟪y,x⟫| ^ s :=
    (continuous_const.inner continuous_id).abs.rpow_const fun _ => Or.inr (by linarith)
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) 1)).mono_set
    Metric.ball_subset_closedBall

/-- The integral over the ball depends only on the norm. -/
theorem ball_integral_congr {y z : E} (h : ‖y‖ = ‖z‖) :
    ∫ x in Metric.ball (0 : E) 1, |⟪y,x⟫| ^ s = ∫ x in Metric.ball (0 : E) 1, |⟪z,x⟫| ^ s := by
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (y - z))ᗮ.reflection
  have hR : R y = z := Submodule.reflection_sub h
  have hp := R.measurePreserving.setIntegral_preimage_emb R.toMeasurableEquiv.measurableEmbedding
    (fun x => |⟪z,x⟫| ^ s) (Metric.ball 0 1)
  rw [← hp]
  have hb : R ⁻¹' Metric.ball 0 1 = Metric.ball (0 : E) 1 := by ext x; simp
  rw [hb]
  simp only [← hR,LinearIsometryEquiv.inner_map_map]

/-- The integral over the ball is a multiple of the power of the norm. -/
theorem ball_integral {e : E} (he : ‖e‖ = 1) (y : E) :
    ∫ x in Metric.ball (0 : E) 1, |⟪y,x⟫| ^ s =
      (∫ x in Metric.ball (0 : E) 1, |⟪e,x⟫| ^ s) * ‖y‖ ^ s := by
  rw [ball_integral_congr (z := ‖y‖ • e) (by simp [norm_smul,he]),← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [real_inner_smul_left,abs_mul,abs_norm]
  rw [Real.mul_rpow (norm_nonneg _) (abs_nonneg _),mul_comm]

theorem ball_integral_pos (hs : 1 ≤ s) {e : E} (he : ‖e‖ = 1) :
    0 < ∫ x in Metric.ball (0 : E) 1, |⟪e,x⟫| ^ s := by
  have hc : Continuous fun x : E => |⟪e,x⟫| ^ s :=
    (continuous_const.inner continuous_id).abs.rpow_const fun _ => Or.inr (by linarith)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun x => by positivity)
    (ball_integrable hs e)]
  refine (hc.isOpen_support.inter Metric.isOpen_ball).measure_pos _ ⟨(1/2 : ℝ) • e,?_,?_⟩
  · rw [Function.mem_support,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
    positivity
  · rw [mem_ball_zero_iff,norm_smul,he]
    norm_num

end Rotation

/-- Lemma 1 for `q = 2`. -/
theorem embed_two (hs : 1 ≤ s) {d : ℕ} (x : Fin N → Space 2 d) :
    ∃ y : Fin N → Space s (N*(N-1)/2), ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  cases d with
  | zero => exact ⟨fun _ => 0,fun i j => by rw [Subsingleton.elim (x i) (x j)]; simp⟩
  | succ d =>
  let E := EuclideanSpace ℝ (Fin (d+1))
  let z (i : Fin N) : E := WithLp.toLp 2 (x i).ofLp
  have hz (i j) : dist (x i) (x j) = dist (z i) (z j) := Space.euclidean _ (z i) (z j)
  let e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := (PiLp.norm_single ..).trans norm_one
  let B : Set E := Metric.ball 0 1
  have hB : volume B ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have hB' : volume B ≠ ⊤ := measure_ball_lt_top.ne
  let μ : Measure E := ProbabilityTheory.cond volume B
  have : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hB hB'
  have hT (i j : Fin N) (w : E) :
      |inner ℝ (z i) w - inner ℝ (z j) w| ^ s = |inner ℝ (z i - z j) w| ^ s := by
    rw [inner_sub_left]
  have hm := powers_mean hs μ (fun w i => inner ℝ (z i) w) fun i j => by
    simp only [hT]
    exact (ball_integrable hs _).smul_measure (ENNReal.inv_ne_top.mpr hB)
  let κ := (volume B)⁻¹.toReal * ∫ w in B, |inner ℝ e w| ^ s
  have hκ : 0 < κ := mul_pos
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hB') (ENNReal.inv_ne_top.mpr hB))
    (ball_integral_pos hs he)
  refine embed_of_powers hs x ?_
  convert powers_smul hs hm (inv_nonneg.mpr hκ.le) using 3 with i j
  simp only [hT]
  rw [show μ = (volume B)⁻¹ • volume.restrict B from rfl,integral_smul_measure,
    ball_integral he,smul_eq_mul,← mul_assoc,← mul_assoc,mul_assoc κ⁻¹,
    inv_mul_cancel₀ hκ.ne',one_mul,hz,dist_eq_norm]

end Voting
