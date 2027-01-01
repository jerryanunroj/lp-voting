import Voting.Axis

/-! Section 5.5 and Appendix D.3. The share of loyal voters. -/
noncomputable section
open MeasureTheory
namespace Voting.Limit
variable {l : Limit} {u : l.E}

/-- A voter at the location of the comparator is loyal. -/
theorem loyal_of_zero {ω : l.Ω} (h : l.v ω = 0) : l.Loyal ω := by
  intro i _ hi
  simpa [h] using hi

/-- Equation (near), multiplied out. The voters at the origin and strictly between the
origin and the midpoint cannot both have small shares. -/
theorem Leading.near (h : l.Leading u) {δ : ℝ} (hd : 0 < δ) (hD : 2 + δ ≤ 1 + 2 * l.L)
    (hL : l.L ≤ 1) (hq : 0 < l.q) : δ * l.α u ≤ 2 * l.ι u + 3 * l.z := by
  have hL0 : 0 < l.L := by linarith
  have hα := hq.trans_le (l.midpoint hq h.mem h.unit)
  have hι : 0 ≤ l.ι u := measureReal_nonneg
  have hz : 0 ≤ l.z := measureReal_nonneg
  have hθ : 0 ≤ l.θ u := measureReal_nonneg
  have hlead : l.L * (l.α u + l.ι u) ≤ l.e u * (l.θ u + l.z) := h.lead
  have he : 0 < l.e u := by
    by_contra hn
    nlinarith [mul_pos hL0 hα, mul_nonneg hL0.le hι,
      mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) (add_nonneg hθ hz)]
  have h1 : l.L * l.α u / l.e u ≤ l.θ u + l.z := by
    rw [div_le_iff₀ he]
    nlinarith [mul_nonneg hL0.le hι]
  have h2 : (2 * l.L - l.e u) * l.α u ≤ l.L * (l.L * l.α u / l.e u) := by
    rw [← mul_div_assoc, le_div_iff₀ he]
    nlinarith [mul_nonneg hα.le (sq_nonneg (l.L - l.e u))]
  have h3 := h.negative hq hL0
  have h4 := mul_le_mul_of_nonneg_left h1 hL0.le
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2 * l.L - 1) hα.le,
    mul_le_mul_of_nonneg_right hL hι, mul_le_mul_of_nonneg_right hL hz]

/-- A candidate `i` that attracts a point strictly between the origin and the midpoint is
closer than `1/2` to the midpoint. -/
theorem near_midpoint (hq : 0 < l.q) (hu : u ∈ l.K) (h1 : ‖u‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht' : t < 1/2) {i : l.E} (hi : i ∈ l.K) (h0 : i ≠ 0) (h : ‖t • u - i‖ ≤ t) :
    ‖(1/2 : ℝ) • u - i‖ < 1/2 := by
  have e : (1/2 : ℝ) • u - i = (1/2 - t) • u + (t • u - i) := by module
  have hn : ‖(1/2 - t) • u‖ = 1/2 - t := by
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith)]
  have hle := norm_add_le ((1/2 - t) • u) (t • u - i)
  rw [← e, hn] at hle
  refine lt_of_le_of_ne (by linarith) fun heq => ?_
  have hr : SameRay ℝ ((1/2 - t) • u) (t • u - i) := by
    rw [sameRay_iff_norm_add, ← e, hn]
    linarith
  obtain ⟨r, hr, e'⟩ := hr.exists_nonneg_left (smul_ne_zero (by linarith) (ne_zero_of_unit h1))
  set s := r * (1/2 - t)
  have hs : 0 ≤ s := mul_nonneg hr (by linarith)
  have es : t • u - i = s • u := by rw [← e', smul_smul]
  have hst : s ≤ t := by rwa [es, norm_smul, h1, mul_one, Real.norm_of_nonneg hs] at h
  have ei : i = (t - s) • u := by rw [sub_smul, ← es, sub_sub_cancel]
  have hpos : 0 < t - s := by
    refine lt_of_le_of_ne (by linarith) fun h' => h0 ?_
    rw [ei, ← h', zero_smul]
  linarith [l.on_ray hq hu h1 hpos (ei ▸ hi)]

/-- If a voter strictly between the origin and the midpoint is not loyal, a share of at
least `q` of the voters is off the axis. -/
theorem off_axis_of_not_loyal (hq : 0 < l.q) (hu : u ∈ l.K) (h1 : ‖u‖ = 1) {ω : l.Ω} {t : ℝ}
    (ht : 0 < t) (ht' : t < 1/2) (hv : l.v ω = t • u) (hω : ¬ l.Loyal ω) :
    l.q ≤ l.χ u := by
  unfold Loyal at hω
  push Not at hω
  obtain ⟨i, hi, h0, h⟩ := hω
  have norm_u (s : ℝ) : ‖s • u‖ = |s| := by rw [norm_smul, h1, mul_one, Real.norm_eq_abs]
  rw [hv, norm_u, abs_of_pos ht] at h
  have hm := near_midpoint hq hu h1 ht ht' hi h0 h
  have hi1 : ‖i‖ < 1 := by
    have := norm_sub_norm_le i (t • u)
    rw [norm_sub_rev, norm_u, abs_of_pos ht] at this
    linarith
  have hne : u ≠ i := by
    rintro rfl
    exact hi1.ne h1
  refine (l.balance u hu i hi hne).trans (real_mono_ae ?_)
  filter_upwards [l.norm_v_le] with ω' hω' hle s hs
  change ‖l.v ω' - u‖ ≤ ‖l.v ω' - i‖ at hle
  rw [hs, norm_u] at hω'
  rw [hs, show s • u - u = (s - 1) • u by module, norm_u,
    abs_of_nonpos (by linarith [le_abs_self s])] at hle
  rcases le_or_gt s 0 with h' | h'
  · have := norm_sub_le (s • u) i
    rw [norm_u, abs_of_nonpos h'] at this
    linarith
  · rw [abs_of_pos h'] at hω'
    have := norm_add_le ((s - 1/2) • u) ((1/2 : ℝ) • u - i)
    rw [show (s - 1/2) • u + ((1/2 : ℝ) • u - i) = s • u - i by module, norm_u,
      abs_of_nonpos (by linarith)] at this
    linarith

/-- The count when a share of at least `q` of the voters is off the axis. -/
theorem Leading.origin_share (h : l.Leading u) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hD : 2 + δ ≤ 1 + 2 * l.L) (hL : l.L ≤ 1) (hq : 1/3 - δ/48 ≤ l.q) (hχ : l.q ≤ l.χ u) :
    3 * δ / 80 ≤ l.z := by
  have hq0 : 0 < l.q := by linarith
  have hL0 : 0 < l.L := by linarith
  have hα := l.midpoint hq0 h.mem h.unit
  have hι : 0 ≤ l.ι u := measureReal_nonneg
  have hz : 0 ≤ l.z := measureReal_nonneg
  have hθ : 0 ≤ l.θ u := measureReal_nonneg
  have hs := l.shares hq0 h.mem h.unit
  have hlead : l.L * (l.α u + l.ι u) ≤ l.e u * (l.θ u + l.z) := h.lead
  rcases le_or_gt l.q l.z with hzq | hzq
  · linarith
  have hχ0 : 0 < l.χ u := hq0.trans_le hχ
  have he : l.e u ≤ l.L * (1 + l.z / l.q) := by
    have h1 : l.e u ≤ l.L * (l.χ u + l.z) / l.χ u :=
      (le_div_iff₀ hχ0).2 (h.off_axis hq0 hL0)
    have h2 : l.z / l.χ u ≤ l.z / l.q := div_le_div_of_nonneg_left hz hq0 hχ
    calc l.e u ≤ l.L * (l.χ u + l.z) / l.χ u := h1
      _ = l.L * (1 + l.z / l.χ u) := by field_simp
      _ ≤ _ := by gcongr
  set x := l.z / l.q
  have hx : 0 ≤ x := div_nonneg hz hq0.le
  have hx1 : x < 1 := (div_lt_one hq0).2 hzq
  have hxq : x * l.q = l.z := div_mul_cancel₀ _ hq0.ne'
  have h1 : l.α u + l.ι u ≤ (1 + x) * (l.θ u + l.z) := by
    refine le_of_mul_le_mul_left ?_ hL0
    calc l.L * (l.α u + l.ι u) ≤ l.e u * (l.θ u + l.z) := hlead
      _ ≤ l.L * (1 + x) * (l.θ u + l.z) := by gcongr
      _ = _ := by ring
  have h2 : (l.α u + l.ι u) * (1 - x) ≤ l.θ u + l.z := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hx1.le),
      mul_nonneg (mul_nonneg hx hx) (add_nonneg hθ hz)]
  have h3 : l.ι u ≤ δ / 16 + l.z := by
    nlinarith [mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 hx1.le),
      mul_nonneg hι (sub_nonneg.2 hx1.le)]
  have h4 := h.near hd hD hL hq0
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : 5/16 ≤ l.α u) hd.le]

/-- Lemma 8. A measurable set of loyal voters has a share of at least `3δ/80`. -/
theorem loyal (l : Limit) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hD : 2 + δ ≤ 1 + 2 * l.L)
    (hL : l.L ≤ 1) (hq : 1/3 - δ/48 ≤ l.q) :
    ∃ A : Set l.Ω, MeasurableSet A ∧ (∀ ω ∈ A, l.Loyal ω) ∧ 3 * δ / 80 ≤ l.μ.real A := by
  have hq0 : 0 < l.q := by linarith
  obtain ⟨u, h⟩ := l.exists_leading hq0 (by linarith)
  have hu0 := ne_zero_of_unit h.unit
  by_cases hall : ∀ ω, (∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ l.v ω = t • u) → l.Loyal ω
  · refine ⟨{ω | ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ l.v ω = t • u} ∪ {ω | l.v ω = 0},
      (measurable_inner hu0).union measurable_origin, ?_, ?_⟩
    · rintro ω (hω | hω)
      exacts [hall ω hω, loyal_of_zero hω]
    · rw [measureReal_union ?_ measurable_origin]
      · change _ ≤ l.ι u + l.z
        have hα := l.midpoint hq0 h.mem h.unit
        have hι : 0 ≤ l.ι u := measureReal_nonneg
        nlinarith [h.near hd hD hL hq0,
          mul_le_mul_of_nonneg_left (by linarith : 5/16 ≤ l.α u) hd.le]
      · refine Set.disjoint_left.2 ?_
        rintro ω ⟨t, ht, -, e⟩ h'
        exact smul_ne_zero ht.ne' hu0 (e.symm.trans h')
  · push Not at hall
    obtain ⟨ω, ⟨t, ht, ht', hv⟩, hω⟩ := hall
    exact ⟨{ω | l.v ω = 0}, measurable_origin, fun ω => loyal_of_zero,
      h.origin_share hd hd' hD hL hq (off_axis_of_not_loyal hq0 h.mem h.unit ht ht' hv hω)⟩

end Voting.Limit
