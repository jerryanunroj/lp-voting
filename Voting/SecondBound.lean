import Voting.Axis

/-! Section 5.4 and Appendix D.2. The majority bound for balanced profiles. -/
noncomputable section
open MeasureTheory
namespace Voting.Limit

/-- Equation (product). -/
theorem product_bound {β σ τ e L x : ℝ} (hL : 0 < L) (he : 0 < e) (hx : 0 ≤ x) (hσ : 0 ≤ σ)
    (h1 : L * β ≤ e * σ) (h2 : e * x ≤ L * τ) : β * x ≤ σ * τ := by
  have h3 : L * β * (e * x) ≤ e * σ * (L * τ) :=
    (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine le_of_mul_le_mul_left ?_ (mul_pos hL he)
  linarith

/-- Equation (quarter). Here `β` and `x` are the shares in the cone on and off the axis,
`y` is the share off the axis outside the cone, and `θ + z + y` is the share outside. -/
theorem quarter {β θ z x y q : ℝ} (hq : 1/4 ≤ q) (hβ : q ≤ β) (hθ : 0 ≤ θ) (hy : 0 ≤ y)
    (hsum : β + θ + z + (x + y) = 1) (hσ : β < 2 * (θ + z))
    (hprod : β * x ≤ (θ + z) * (y + z)) (hc : 0 < x + y → q ≤ θ + (x + y)) :
    1/3 < θ + z + y ∨ (1 + q) / 4 ≤ θ + z + y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h3, h4⟩ := hcon
  have hpos : 0 < x + y := by
    by_contra h
    linarith
  have hc := hc hpos
  rcases le_or_gt x (θ + z) with h | h
  · have h5 : (θ + z) * (2 * x + β - 2 * (θ + z)) ≤ (θ + z) * (y + z) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hσ.le) (sub_nonneg.2 h)]
    have := le_of_mul_le_mul_left h5 (by linarith)
    linarith
  · have h5 : β < y + z := by
      by_contra h6
      push Not at h6
      have h7 : (θ + z) * (y + z) ≤ (θ + z) * β :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
      nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < β)]
    set ζ := θ + z + y with hζ
    have h6 : β * x ≤ ζ * ζ :=
      hprod.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    have h7 : ζ * (1 - 3 * ζ) ≤ (ζ - β) * (x - ζ) := by
      have : x = 1 - ζ - β := by linarith
      rw [this] at h6 ⊢
      nlinarith
    have h8 : (ζ - β) * (x - ζ) ≤ (ζ - β) * ζ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have := le_of_mul_le_mul_left (h7.trans (h8.trans_eq (mul_comm _ _))) (by linarith)
    linarith

/-- Case 2 in the proof of Proposition 2(b). The support cone contains at most the shares
`θ` on the negative ray and `x` off the axis. -/
theorem second_case {α ι θ z x y e q L : ℝ} (hq : 1/4 ≤ q) (hα : q ≤ α) (hι : 0 ≤ ι)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 < e) (he' : e ≤ 1) (hL : 1/2 < L)
    (hsum : α + ι + θ + z + (x + y) = 1)
    (hneg : L * θ ≤ (1 - e) * α + (1 + L) * (ι + z))
    (hprod : (α + ι) * x ≤ (θ + z) * (y + z)) :
    θ + x < 1 - (1 + 4 * q) / 7 := by
  have h1 : θ ≤ 2 * ((1 - e) * α) + 3 * (ι + z) := by
    refine le_of_mul_le_mul_left (hneg.trans ?_) (by linarith : 0 < L)
    have h2 : 0 ≤ (1 - e) * α := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * L - 1) h2,
      mul_nonneg (by linarith : 0 ≤ 2 * L - 1) (add_nonneg hι hz)]
  have h3 : x ≤ 3 * (ι + z + y) := by
    refine le_of_mul_le_mul_left (hprod.trans ?_) (by linarith : 0 < α + ι)
    calc (θ + z) * (y + z) ≤ (3 * (α + ι)) * (ι + z + y) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = _ := by ring
  have h4 : 0 < e * α := mul_pos he (by linarith)
  linarith

set_option linter.unusedVariables false in
/-- The bound (goal) in the proof of Proposition 2(b). -/
theorem second (l : Limit) (hq : 1/4 ≤ l.q) (hq' : l.q < 1/3) (hL : 1/2 < l.L) (hL' : l.L ≤ 1)
    {j : l.E} (hj : j ∈ l.K) (h0 : j ≠ 0) :
    l.μ.real {ω | ‖l.v ω - j‖ ≤ ‖l.v ω‖} < 1 - (1 + 4 * l.q) / 7 := by
  have hq0 : 0 < l.q := by linarith
  have hL0 : 0 < l.L := by linarith
  obtain ⟨u, hu⟩ := l.exists_leading hq0 hL0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by simp [hu.unit])
  have hoff := measurableSet_off_axis l.meas hu0
  have hcone := measurableSet_cone l.meas h0
  have hsum := l.shares hq0 hu.mem hu.unit
  have hα := l.midpoint hq0 hu.mem hu.unit
  have hlead := hu.lead
  have hneg := hu.negative hq0 hL0
  have hc := hu.off_positive hq0 hL0
  set P : Set l.Ω := {ω | ∀ t : ℝ, l.v ω ≠ t • u}
  set H : Set l.Ω := {ω | l.v ω ∈ cone j}
  have hH : MeasurableSet H := l.hv hcone
  have hsplit : l.μ.real (P ∩ H) + l.μ.real (P \ H) = l.χ u :=
    measureReal_inter_add_sdiff hH
  have hopp : l.e u * l.μ.real (P ∩ H) ≤ l.L * (l.μ.real (P \ H) + l.z) := by
    have mem (x : l.E) : (∀ t : ℝ, -x ≠ t • u) ↔ ∀ t : ℝ, x ≠ t • u := by
      constructor <;> intro h t e <;> refine h (-t) ?_
      · rw [e, neg_smul]
      · rw [neg_smul, ← e, neg_neg]
    set N : Set l.E := {x | -x ∈ cone j} ∩ {x | ∀ t : ℝ, x ≠ t • u} with hN
    have hneg : {x : l.E | -x ∈ N} = cone j ∩ {x | ∀ t : ℝ, x ≠ t • u} := by
      ext x
      exact and_congr (by simp) (mem x)
    have h := hu.opposite hq0 hL0 (N := N) ((measurableSet_neg_cone l.meas h0).inter hoff)
      (hneg ▸ hcone.inter hoff) ?_ fun x hx => hx.2
    · have e : {ω | -l.v ω ∈ N} = P ∩ H := by
        ext ω
        exact (Set.ext_iff.1 hneg (l.v ω)).trans and_comm
      rw [e] at h
      refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hL0.le)
      refine measureReal_mono fun ω hω => ⟨hω.2, fun h => ?_⟩
      exact neg_notMem_cone h0 h hω.1
    · intro t ht x hx
      refine ⟨?_, fun s e => hx.2 (t⁻¹ * s) ?_⟩
      · change -(t • x) ∈ cone j
        rw [← smul_neg]
        exact cone_smul hx.1 ht
      · rw [mul_smul, ← e, inv_smul_smul₀ ht.ne']
  have hsub : l.μ.real {ω | ‖l.v ω - j‖ ≤ ‖l.v ω‖} ≤ l.μ.real H :=
    measureReal_mono fun ω h => Supports.mem_cone h
  have hx : 0 ≤ l.μ.real (P ∩ H) := measureReal_nonneg
  have hy : 0 ≤ l.μ.real (P \ H) := measureReal_nonneg
  have hι : 0 ≤ l.ι u := measureReal_nonneg
  have hθ : 0 ≤ l.θ u := measureReal_nonneg
  have hz : 0 ≤ l.z := measureReal_nonneg
  have he' : l.e u ≤ 1 := measureReal_le_one
  rw [← hsplit] at hsum hc
  have hsum' : l.β u + l.θ u + l.z + (l.μ.real (P ∩ H) + l.μ.real (P \ H)) = 1 := hsum
  have hβ : l.q ≤ l.β u := hα.trans (le_add_of_nonneg_right hι)
  have hσ : l.β u < 2 * (l.θ u + l.z) := by
    have h1 : l.e u * (l.θ u + l.z) ≤ 1 * (l.θ u + l.z) :=
      mul_le_mul_of_nonneg_right he' (add_nonneg hθ hz)
    nlinarith [mul_pos (sub_pos.2 hL) (hq0.trans_le hβ)]
  have he := hu.draw_pos hq0 hL0
  have hprod := product_bound hL0 he hx (add_nonneg hθ hz) hlead hopp
  -- The cone contains at most one ray of the axis.
  by_cases huj : u ∈ cone j
  · have hle : l.μ.real H ≤ l.β u + l.μ.real (P ∩ H) := by
      refine (real_mono_ae (B := ({ω | l.v ω = (1/2 : ℝ) • u} ∪
        {ω | ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ l.v ω = t • u}) ∪ (P ∩ H)) ?_).trans
        ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
      filter_upwards [l.norm_v_le] with ω hω h
      by_cases hP : ω ∈ P
      · exact .inr ⟨hP, h⟩
      simp only [P, Set.mem_ofPred_eq, not_forall, not_not] at hP
      obtain ⟨t, e⟩ := hP
      have h : t • u ∈ cone j := e ▸ h
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · refine absurd h ?_
        have := neg_notMem_cone h0 (cone_smul huj (neg_pos.2 ht))
        rwa [neg_smul, neg_neg] at this
      · exact absurd (zero_smul ℝ u ▸ h) (zero_notMem_cone h0)
      · exact .inl (l.positive_cases hu.unit hω ht e)
    rcases quarter hq hβ hθ hy hsum' hσ hprod hc with h | h <;> linarith
  · have hle : l.μ.real H ≤ l.θ u + l.μ.real (P ∩ H) := by
      refine (measureReal_mono (s₂ := {ω | ∃ t : ℝ, 0 < t ∧ l.v ω = -(t • u)} ∪ (P ∩ H))
        fun ω h => ?_).trans (measureReal_union_le _ _)
      by_cases hP : ω ∈ P
      · exact .inr ⟨hP, h⟩
      simp only [P, Set.mem_ofPred_eq, not_forall, not_not] at hP
      obtain ⟨t, e⟩ := hP
      have h : t • u ∈ cone j := e ▸ h
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact .inl ⟨-t, neg_pos.2 ht, by rw [e, neg_smul, neg_neg]⟩
      · exact absurd (zero_smul ℝ u ▸ h) (zero_notMem_cone h0)
      · refine absurd (cone_smul h (inv_pos.2 ht)) ?_
        rwa [inv_smul_smul₀ ht.ne']
    exact (hsub.trans hle).trans_lt
      (second_case hq hα hι hz hx hy he he' hL hsum hneg hprod)

end Voting.Limit
