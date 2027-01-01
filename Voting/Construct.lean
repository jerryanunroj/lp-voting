import Voting.Trial
import Voting.Loeb
import Voting.Limit
import Voting.Measurability

/-! Section 5.1 and Appendix C. The limiting election of a sequence of elections in
normed spaces with a common modulus of convexity. The labels of Lemma 4 pass to the
limit after a rescaling of the candidate locations. The identity is used when all
candidate radii are bounded, and `compress` in general. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Voting

/-- A bounded sequence of reals has a limit along an ultrafilter. -/
theorem exists_limit (U : Ultrafilter ℕ) {f : ℕ → ℝ} {a b : ℝ} (h : ∀ᶠ k in U, f k ∈ Icc a b) :
    ∃ r ∈ Icc a b, Tendsto f U (𝓝 r) :=
  isCompact_Icc.ultrafilter_le_nhds (U.map f) (le_principal_iff.mpr h)

section Rays
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Shortening one vector does not increase the gap in the triangle inequality. -/
theorem gap_shorten (x y : X) {θ : ℝ} (h : θ ∈ Icc (0:ℝ) 1) :
    ‖x‖ + ‖θ • y‖ - ‖x + θ • y‖ ≤ ‖x‖ + ‖y‖ - ‖x + y‖ := by
  have e : x + y = (x + θ • y) + (1-θ) • y := by module
  have hn := norm_add_le (x + θ • y) ((1-θ) • y)
  rw [← e,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.2)] at hn
  rw [norm_smul,Real.norm_of_nonneg h.1]
  linarith

/-- The factor that maps a vector to the open unit ball and keeps its direction. -/
def shrink (x : X) : ℝ := (1 + ‖x‖)⁻¹
def compress (x : X) : X := shrink x • x
omit [NormedSpace ℝ X] in
theorem shrink_mem (x : X) : shrink x ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold shrink; positivity,inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])⟩
theorem norm_compress (x : X) : ‖compress x‖ = 1 - shrink x := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [compress,norm_smul,Real.norm_of_nonneg (shrink_mem x).1,shrink]
  field_simp
  ring
theorem compress_neg (x : X) : compress (-x) = - compress x := by
  simp [compress,shrink]
end Rays

namespace Ultra
variable {U : Ultrafilter ℕ} {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)]
  [∀ k, NormedSpace ℝ (E k)] {x y : ∀ k, E k}

theorem bdd_compress : Bdd U (fun k => compress (y k)) :=
  ⟨1,.of_forall fun k => by linarith [norm_compress (y k),(shrink_mem (y k)).1]⟩

/-- The observation in Appendix C. The norms of the second sequence can be unbounded. -/
theorem same_ray (hm : Modulus E) {θ : ℕ → ℝ} (hθ : ∀ k, θ k ∈ Icc (0:ℝ) 1)
    (hx : Bdd U x) (h0 : mk U x ≠ 0) (hy : Bdd U fun k => θ k • y k)
    (h : Tendsto (fun k => ‖x k‖ + ‖y k‖ - ‖x k + y k‖) U (𝓝 0)) :
    ∃ t : ℝ, 0 ≤ t ∧ mk U (fun k => θ k • y k) = t • mk U x := by
  have _ := strictly_convex (U := U) hm
  have hxy : Bdd U fun k => x k + θ k • y k := by
    obtain ⟨⟨M,hM⟩,N,hN⟩ := hx,hy
    exact ⟨M+N,(hM.and hN).mono fun k h => (norm_add_le _ _).trans (add_le_add h.1 h.2)⟩
  have hg := squeeze_zero (fun k => sub_nonneg.mpr (norm_add_le (x k) (θ k • y k)))
    (fun k => gap_shorten (x k) (y k) (hθ k)) h
  have he := tendsto_nhds_unique hg
    (((tendsto_norm hx).add (tendsto_norm hy)).sub (tendsto_norm hxy))
  rw [mk_add hx hy] at he
  have hr : ‖mk U x + mk U fun k => θ k • y k‖ = ‖mk U x‖ + ‖mk U fun k => θ k • y k‖ := by
    linarith
  obtain ⟨t,ht,e⟩ := (sameRay_iff_norm_add.mpr hr).exists_nonneg_left h0
  exact ⟨t,ht,e.symm⟩

/-- If `y - x` has the direction of `x`, then so does `y`, also if its norm is infinite. -/
theorem compress_through (hm : Modulus E) (hx : Bdd U x) (h0 : mk U x ≠ 0)
    (h : Tendsto (fun k => ‖x k‖ + ‖y k - x k‖ - ‖y k‖) U (𝓝 0)) :
    ∃ t : ℝ, 0 < t ∧ mk U (fun k => compress (y k)) = t • mk U x := by
  let θ (k : ℕ) := shrink (y k)
  have hθ (k) : θ k ∈ Icc (0:ℝ) 1 := shrink_mem _
  obtain ⟨r,hr,hlim⟩ := exists_limit U (.of_forall hθ)
  have hsum (k) : θ k • (y k - x k) = compress (y k) - θ k • x k := smul_sub _ _ _
  have hbx : Bdd U fun k => θ k • x k := by
    obtain ⟨M,hM⟩ := hx
    refine ⟨M,hM.mono fun k hk => le_trans ?_ hk⟩
    rw [norm_smul,Real.norm_of_nonneg (hθ k).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ k).2
  have hb : Bdd U fun k => θ k • (y k - x k) := by
    obtain ⟨⟨M,hM⟩,N,hN⟩ := hbx,bdd_compress (U := U) (y := y)
    exact ⟨N+M,(hN.and hM).mono fun k h =>
      (congrArg norm (hsum k)).trans_le ((norm_sub_le _ _).trans (add_le_add h.1 h.2))⟩
  obtain ⟨t,ht,he⟩ := same_ray hm hθ hx h0 hb (by simpa only [add_sub_cancel] using h)
  simp only [hsum] at he
  rw [mk_sub bdd_compress hbx,mk_smul hlim hx,sub_eq_iff_eq_add,← add_smul] at he
  refine ⟨t+r,lt_of_le_of_ne (add_nonneg ht hr.1) fun hz => ?_,he⟩
  rw [← hz,zero_smul] at he
  have hn := tendsto_norm (bdd_compress (U := U) (y := y))
  simp only [he,norm_zero,norm_compress] at hn
  have h1 : Tendsto (fun k => shrink (y k)) U (𝓝 1) := by
    simpa using hn.const_sub 1
  have h2 : Tendsto (fun k => ‖y k‖) U (𝓝 0) := by
    have := (h1.inv₀ one_ne_zero).sub_const 1
    simpa [shrink] using this
  have h3 := le_of_tendsto_of_tendsto' ((tendsto_norm hx).sub h) h2
    (fun k => by linarith [norm_nonneg (y k - x k)])
  rw [sub_zero] at h3
  exact h0 (norm_le_zero_iff.mp h3)

/-- If the triangle inequality for `x` and `-y` is tight, then `y` is zero or has the
direction opposite to `x`. -/
theorem compress_opposite (hm : Modulus E) (hx : Bdd U x) (h0 : mk U x ≠ 0)
    (h : Tendsto (fun k => ‖x k‖ + ‖y k‖ - ‖x k - y k‖) U (𝓝 0)) :
    ∃ t : ℝ, 0 ≤ t ∧ mk U (fun k => compress (y k)) = -(t • mk U x) := by
  obtain ⟨t,ht,he⟩ := same_ray hm (y := fun k => - y k) (fun k => shrink_mem (- y k)) hx h0
    bdd_compress (by simpa only [norm_neg,sub_eq_add_neg] using h)
  refine ⟨t,ht,?_⟩
  change mk U (fun k => compress (- y k)) = _ at he
  simp only [compress_neg,mk_neg] at he
  rw [← he,neg_neg]
end Ultra

namespace Trial
variable {V C X : Type} [Fintype V] [Fintype C] {p : Profile V C}
  [NormedAddCommGroup X] [NormedSpace ℝ X] (t : Trial p X)
open Sample

/-- Locations relative to the comparator, at the scale `z`. -/
def loc (j : C) : X := t.z • (t.x.z j - t.x.z t.a)
def voter (i : V) : X := t.z • (t.x.v i - t.x.z t.a)
@[simp] theorem loc_a : t.loc t.a = 0 := by simp [loc]
theorem norm_loc (j) : ‖t.loc j‖ = t.rad j := by
  rw [loc,norm_smul,Real.norm_of_nonneg t.hz.le,rad,dist_comm,dist_eq_norm]
theorem norm_voter (i) : ‖t.voter i‖ = t.r i / 2 := by
  rw [voter,norm_smul,Real.norm_of_nonneg t.hz.le,r,dist_eq_norm]
  ring
theorem norm_voter_sub (i j) : ‖t.voter i - t.loc j‖ = t.Y i j + t.r i / 2 := by
  rw [voter,loc,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg t.hz.le,
    Y,r,dist_eq_norm,dist_eq_norm]
  ring
theorem closer {i j k} (h : p.pref i j k) :
    ‖t.voter i - t.loc j‖ ≤ ‖t.voter i - t.loc k‖ := by
  rw [norm_voter_sub,norm_voter_sub]
  linarith [t.rank h]

/-- The gaps in the three triangle inequalities at the end of Appendix C. -/
theorem gap_c (w : Sample p) :
    ‖t.voter (v w)‖ + ‖t.loc (c w) - t.voter (v w)‖ - ‖t.loc (c w)‖ ∈ Icc 0 (t.err w) := by
  rw [norm_sub_rev,norm_voter_sub,norm_voter,norm_loc]
  constructor <;> linarith [t.cg w,t.below (v w) (c w)]
theorem gap_s (w : Sample p) :
    ‖t.voter (v w)‖ + ‖t.loc (s w)‖ - ‖t.voter (v w) - t.loc (s w)‖ ∈ Icc 0 (t.err w) := by
  rw [norm_voter_sub,norm_voter,norm_loc]
  constructor <;> linarith [t.sg w,t.above (v w) (s w)]
theorem gap_f (w : Sample p) :
    ‖t.voter (v w)‖ + ‖t.loc (f w)‖ - ‖t.voter (v w) - t.loc (f w)‖ ∈ Icc 0 (t.err w) := by
  rw [norm_voter_sub,norm_voter,norm_loc]
  constructor <;> linarith [t.fg w,t.above (v w) (f w)]

omit [NormedSpace ℝ X] in
/-- Equation (conserve) before the limit. -/
theorem conserve {A : Set C} (h : t.a ∉ A) : t.L * t.law.law (fun w => c w ∈ A) =
    t.law.law (fun w => s w ∈ A) + t.L * t.law.law (fun w => f w ∈ A) := by
  have hh := t.labels (fun j => bit (j ∈ A))
  rwa [bit_not h,sub_zero] at hh
end Trial

/-- A sequence of elections with labels whose total slack tends to zero. The scale is
chosen such that the voter distances have bounded means. -/
structure Run where
  V : ℕ → Type
  C : ℕ → Type
  E : ℕ → Type
  [vf : ∀ k, Fintype (V k)]
  [cf : ∀ k, Fintype (C k)]
  [e1 : ∀ k, NormedAddCommGroup (E k)]
  [e2 : ∀ k, NormedSpace ℝ (E k)]
  p : ∀ k, Profile (V k) (C k)
  t : ∀ k, Trial (p k) (E k)
  modulus : Modulus E
  L : ℝ
  rate : Tendsto (fun k => (t k).L) atTop (𝓝 L)
  slack : Tendsto (fun k => (t k).σ) atTop (𝓝 0)
  B : ℝ
  mean : ∀ k, (t k).M ≤ B

attribute [instance] Run.vf Run.cf Run.e1 Run.e2

namespace Run
open Sample
variable (l : Run)
/-- The ultrafilter along which all limits are taken. -/
abbrev U : Ultrafilter ℕ := hyperfilter ℕ
theorem hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
abbrev Ω := Seq U fun k => Sample (l.p k)
def μ : Measure l.Ω := loeb U fun k => (l.t k).law
instance : IsProbabilityMeasure l.μ := inferInstanceAs (IsProbabilityMeasure (loeb _ _))

/-- The voter in the limiting election. -/
def voter (ω : l.Ω) : Ultra U l.E := .mk U fun k => (l.t k).voter (v (ω k))
/-- The location of a sequence of candidates, after applying the maps `φ`. -/
def point (φ : ∀ k, l.E k → l.E k) (j : Seq U l.C) : Ultra U l.E :=
  .mk U fun k => φ k ((l.t k).loc (j k))
theorem measurable_voter : Measurable l.voter := measurable_point U fun k w => (l.t k).voter (v w)
theorem measurable_label (φ : ∀ k, l.E k → l.E k) : Measurable (l.point φ) :=
  measurable_point U fun k j => φ k ((l.t k).loc j)
theorem point_a {φ : ∀ k, l.E k → l.E k} (h0 : ∀ k, φ k 0 = 0) :
    l.point φ (fun k => (l.t k).a) = 0 := by
  simp only [point,Trial.loc_a,h0,Ultra.mk_zero]

/-- The voter and the labels in the limiting election (Facts 1 and 3). -/
def labels (φ : ∀ k, l.E k → l.E k) (h0 : ∀ k, φ k 0 = 0) : Labels where
  E := Ultra U l.E
  e3 := Ultra.strictly_convex l.modulus
  meas := measurable_dist_to U l.E
  Ω := l.Ω
  μ := l.μ
  v := l.voter
  S ω := l.point φ (lift U (fun _ => s) ω)
  C ω := l.point φ (lift U (fun _ => c) ω)
  F ω := l.point φ (lift U (fun _ => f) ω)
  hv := l.measurable_voter
  hS := (l.measurable_label φ).comp (measurable_lift U _)
  hC := (l.measurable_label φ).comp (measurable_lift U _)
  hF := (l.measurable_label φ).comp (measurable_lift U _)
  L := l.L
  conserve _ hA h := conserve_lift U (fun k => (l.t k).law) hU (fun _ => c) (fun _ => s)
    (fun _ => f) (fun k => (l.t k).a) (fun k => (l.t k).hl.le) (l.rate.mono_left hU)
    (fun k _ h => (l.t k).conserve h) (l.measurable_label φ hA)
    (fun hh => h (l.point_a h0 ▸ hh))

/-- Almost every voter has a location. -/
theorem ae_voter : ∀ᵐ ω ∂l.μ, Ultra.Bdd U fun k => (l.t k).voter (v (ω k)) :=
  ae_bounded U (fun k => (l.t k).law) hU (f := fun k w => ‖(l.t k).voter (v w)‖)
    (fun _ _ => norm_nonneg _) (M := l.B/2) (.of_forall fun k => by
    simp only [Trial.norm_voter,Lot.div,Trial.E_r]
    linarith [l.mean k])

/-- Both terms of the slack vanish almost surely. -/
theorem ae_err : ∀ᵐ ω ∂l.μ, Tendsto (fun k => (l.t k).err (ω k)) U (𝓝 0) :=
  ae_tendsto_zero U _ hU (fun k => (l.t k).en) (squeeze_zero
    (fun k => (l.t k).law.ge (l.t k).en) (fun k => (l.t k).E_err) (l.slack.mono_left hU))

/-- The limiting election without a bound on the candidate radii (Fact 4). -/
def rayLimit : RayLimit where
  toLabels := l.labels (fun _ => compress) (fun _ => smul_zero _)
  rays := by
    change ∀ᵐ ω ∂l.μ, _
    filter_upwards [l.ae_voter,l.ae_err] with ω hb he h0
    have lim {g : ℕ → ℝ} (h : ∀ k, g k ∈ Icc 0 ((l.t k).err (ω k))) : Tendsto g U (𝓝 0) :=
      squeeze_zero (fun k => (h k).1) (fun k => (h k).2) he
    exact ⟨Ultra.compress_through l.modulus hb h0 (lim fun k => (l.t k).gap_c _),
      Ultra.compress_opposite l.modulus hb h0 (lim fun k => (l.t k).gap_s _),
      Ultra.compress_opposite l.modulus hb h0 (lim fun k => (l.t k).gap_f _)⟩

/-- A lower bound on the vote shares of `i` against `j` passes to the limit. -/
theorem share_le {i j : ∀ k, l.C k} (hi : Ultra.Bdd U fun k => (l.t k).loc (i k))
    (hj : Ultra.Bdd U fun k => (l.t k).loc (j k)) {c : ℝ}
    (h : ∀ᶠ k in U, c ≤ (l.t k).W.law fun v => (l.p k).pref v (i k) (j k)) :
    c ≤ l.μ.real {ω | ‖l.voter ω - l.point (fun _ => id) i‖ ≤
      ‖l.voter ω - l.point (fun _ => id) j‖} := by
  let A (k : ℕ) : Set (Sample (l.p k)) := {w | (l.p k).pref (v w) (i k) (j k)}
  have hA := ge_of_tendsto (loeb_internal U (fun k => (l.t k).law) hU A)
    (h.mono fun k hk => hk.trans_eq ((l.t k).prob_v _).symm)
  refine hA.trans (real_mono_ae ?_)
  filter_upwards [l.ae_voter] with ω hb hω
  exact le_of_tendsto_of_tendsto (Ultra.tendsto_dist hb hi) (Ultra.tendsto_dist hb hj)
    (Eventually.mono hω fun k hk => (l.t k).closer hk)
end Run

end Voting
