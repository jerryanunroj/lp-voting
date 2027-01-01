import Voting.LpSpace
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Uniform convexity of `ℓ_s^d` with a modulus that does not depend on the
dimension and is common to all exponents in a compact interval `[a,b]`, `1 < a`.
The proof is elementary. A one-variable inequality is summed over the
coordinates. -/
noncomputable section
open Set
namespace Voting

/-- A common modulus of convexity for a family of normed spaces. -/
def Modulus {ι : Type} (E : ι → Type) [∀ k, NormedAddCommGroup (E k)] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ι) (x y : E k),
    ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - δ

/-- The function `|t|^s` is strictly convex at the midpoint. -/
theorem rpow_mid_lt {s x y : ℝ} (hs : 1 < s) (hne : x ≠ y) :
    |(x + y) / 2| ^ s < (|x| ^ s + |y| ^ s) / 2 := by
  have h0 : 0 < s := by linarith
  by_cases h : |x| = |y|
  · obtain h' | h' := abs_eq_abs.mp h
    · exact absurd h' hne
    · have hy : y ≠ 0 := by rintro rfl; exact hne (by simpa using h')
      have : 0 < |y| ^ s := Real.rpow_pos_of_pos (abs_pos.mpr hy) s
      rw [h,h']
      simp only [neg_add_cancel,zero_div,abs_zero,Real.zero_rpow h0.ne']
      linarith
  · have hc := (strictConvexOn_rpow hs).2 (mem_Ici.mpr (abs_nonneg x))
      (mem_Ici.mpr (abs_nonneg y)) h (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have hm : |(x + y) / 2| ^ s ≤ (1 / 2 * |x| + 1 / 2 * |y|) ^ s := by
      apply Real.rpow_le_rpow (abs_nonneg _) _ h0.le
      rw [abs_div,abs_two]
      linarith [abs_add_le x y]
    linarith

theorem rpow_mid_le {s : ℝ} (hs : 1 < s) (x y : ℝ) :
    |(x + y) / 2| ^ s ≤ (|x| ^ s + |y| ^ s) / 2 := by
  by_cases h : x = y
  · subst h
    simp
  · exact (rpow_mid_lt hs h).le

/-- The one-variable inequality for pairs in the unit square. -/
theorem scalar_unit {a b : ℝ} (ha : 1 < a) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, ∀ x y : ℝ, max |x| |y| = 1 →
      |(x + y) / 2| ^ s + c * (|x - y| ^ s - η * (|x| ^ s + |y| ^ s))
        ≤ (|x| ^ s + |y| ^ s) / 2 := by
  let A : Set (ℝ × ℝ × ℝ) := Icc a b ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1
  have hA : IsCompact A := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have cont (f : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) :
      ContinuousOn (fun q : ℝ × ℝ × ℝ => |f q| ^ q.1) A := by
    intro q hq
    have hp : 0 < q.1 := by linarith [hq.1.1]
    exact (ContinuousAt.rpow hf.abs.continuousAt continuousAt_fst (Or.inr hp)).continuousWithinAt
  have cx := cont (fun q => q.2.1) (by fun_prop)
  have cy := cont (fun q => q.2.2) (by fun_prop)
  have cm := cont (fun q => (q.2.1 + q.2.2) / 2) (by fun_prop)
  have cd := cont (fun q => q.2.1 - q.2.2) (by fun_prop)
  let F : ℝ × ℝ × ℝ → ℝ := fun q => |q.2.1 - q.2.2| ^ q.1 - η * (|q.2.1| ^ q.1 + |q.2.2| ^ q.1)
  let G : ℝ × ℝ × ℝ → ℝ := fun q =>
    (|q.2.1| ^ q.1 + |q.2.2| ^ q.1) / 2 - |(q.2.1 + q.2.2) / 2| ^ q.1
  have cF : ContinuousOn F A := cd.sub (continuousOn_const.mul (cx.add cy))
  have cG : ContinuousOn G A := ((cx.add cy).div_const 2).sub cm
  let K : Set (ℝ × ℝ × ℝ) := (A ∩ F ⁻¹' Ici 0) ∩ {q | max |q.2.1| |q.2.2| = 1}
  have hK : IsCompact K := by
    have h1 : IsCompact (A ∩ F ⁻¹' Ici 0) :=
      hA.of_isClosed_subset (cF.preimage_isClosed_of_isClosed hA.isClosed isClosed_Ici)
        inter_subset_left
    exact h1.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have mem {s x y : ℝ} (hs : s ∈ Icc a b) (h : max |x| |y| = 1) : (s,x,y) ∈ A :=
    ⟨hs,abs_le.mp ((le_max_left _ _).trans h.le),abs_le.mp ((le_max_right _ _).trans h.le)⟩
  have pos : ∀ q ∈ K, 0 < G q := by
    rintro ⟨s,x,y⟩ ⟨⟨hq,hF⟩,hm⟩
    have hs : 1 < s := ha.trans_le hq.1.1
    have hne : x ≠ y := by
      rintro rfl
      change 0 ≤ |x - x| ^ s - η * (|x| ^ s + |x| ^ s) at hF
      change max |x| |x| = 1 at hm
      rw [max_self] at hm
      rw [sub_self,abs_zero,Real.zero_rpow (by linarith),hm,Real.one_rpow] at hF
      linarith
    exact sub_pos.mpr (rpow_mid_lt hs hne)
  obtain ⟨δ,hδ,hG⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, δ ≤ G q := by
    obtain hE | hE := K.eq_empty_or_nonempty
    · exact ⟨1,one_pos,by simp [hE]⟩
    · obtain ⟨q,hq,hm⟩ := hK.exists_isMinOn hE
        (cG.mono fun _ h => h.1.1)
      exact ⟨G q,pos q hq,fun r hr => hm hr⟩
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  refine ⟨δ / 2 ^ b,by positivity,?_⟩
  intro s hs x y hm
  have h1 : 1 < s := ha.trans_le hs.1
  by_cases hF : 0 ≤ F (s,x,y)
  · have hg : δ ≤ (|x| ^ s + |y| ^ s) / 2 - |(x + y) / 2| ^ s :=
      hG (s,x,y) ⟨⟨mem hs hm,hF⟩,hm⟩
    have hd : |x - y| ^ s ≤ 2 ^ b := by
      have h3 : |x - y| ≤ 2 := by
        linarith [abs_sub x y,le_max_left |x| |y|,le_max_right |x| |y|]
      exact (Real.rpow_le_rpow (abs_nonneg _) h3 (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs.2)
    have hb : |x - y| ^ s - η * (|x| ^ s + |y| ^ s) ≤ 2 ^ b := by
      have : 0 ≤ η * (|x| ^ s + |y| ^ s) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ δ / 2 ^ b)
    rw [div_mul_cancel₀ _ h2.ne'] at this
    linarith
  · have hF' : |x - y| ^ s - η * (|x| ^ s + |y| ^ s) ≤ 0 := (not_le.mp hF).le
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ δ / 2 ^ b) hF'
    linarith [rpow_mid_le h1 x y]

/-- The one-variable inequality, uniform in the exponent. -/
theorem scalar_convex {a b : ℝ} (ha : 1 < a) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, ∀ x y : ℝ,
      |(x + y) / 2| ^ s + c * (|x - y| ^ s - η * (|x| ^ s + |y| ^ s))
        ≤ (|x| ^ s + |y| ^ s) / 2 := by
  obtain ⟨c,hc,h⟩ := scalar_unit (b := b) ha hη
  refine ⟨c,hc,fun s hs x y => ?_⟩
  have h0 : 0 < s := by linarith [hs.1]
  let r := max |x| |y|
  obtain hr | hr := (le_max_of_le_left (abs_nonneg x) : 0 ≤ r).eq_or_lt
  · have hx : x = 0 := abs_nonpos_iff.mp (hr ▸ le_max_left _ _)
    have hy : y = 0 := abs_nonpos_iff.mp (hr ▸ le_max_right _ _)
    simp [hx,hy,Real.zero_rpow h0.ne']
  · have hu : max |x / r| |y / r| = 1 := by
      rw [abs_div,abs_div,abs_of_pos hr,max_div_div_right hr.le]
      exact div_self hr.ne'
    have scale (t : ℝ) : |t| ^ s = r ^ s * |t / r| ^ s := by
      rw [← Real.mul_rpow hr.le (abs_nonneg _),abs_div,abs_of_pos hr,mul_div_cancel₀ _ hr.ne']
    have key := mul_le_mul_of_nonneg_left (h s hs _ _ hu) (Real.rpow_nonneg hr.le s)
    rw [scale x,scale y,scale (x - y),scale ((x + y) / 2)]
    have e1 : (x + y) / 2 / r = (x / r + y / r) / 2 := by ring
    have e2 : (x - y) / r = x / r - y / r := by ring
    rw [e1,e2]
    linarith

/-- The spaces `ℓ_s^d` are uniformly convex, uniformly in `d` and in `s ∈ [a,b]`. -/
theorem lp_uniformly_convex {a b : ℝ} (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc a b, ∀ (d : ℕ) (x y : Space s d),
      ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ε ≤ ‖x - y‖ → ‖x + y‖ ≤ 2 - δ := by
  obtain hab | hab := lt_or_ge b a
  · exact ⟨1,one_pos,fun s hs => absurd (hs.1.trans hs.2) hab.not_ge⟩
  have hb : 0 < b := by linarith
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  have hE : 0 < e ^ b := Real.rpow_pos_of_pos he b
  obtain ⟨c,hc,H⟩ := scalar_convex (b := b) ha (by positivity : 0 < e ^ b / 4)
  refine ⟨c * e ^ b / b,by positivity,?_⟩
  intro s hs d x y hx hy hxy
  have h1 : 1 ≤ s := ha.le.trans hs.1
  have h0 : 0 < s := by linarith
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => H s hs (x i) (y i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_add_distrib,← Space.norm_rpow h1 x,← Space.norm_rpow h1 y] at sum
  have hd : ∑ i, |x i - y i| ^ s = ‖x - y‖ ^ s := (Space.norm_rpow h1 (x - y)).symm
  have hm : ∑ i, |(x i + y i) / 2| ^ s = (‖x + y‖ / 2) ^ s := by
    rw [Real.div_rpow (norm_nonneg _) (by norm_num),Space.norm_rpow h1 (x + y),Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_div,abs_two,Real.div_rpow (abs_nonneg _) (by norm_num)]
    rfl
  rw [hd,hm] at sum
  have hx' : ‖x‖ ^ s ≤ 1 := Real.rpow_le_one (norm_nonneg _) hx h0.le
  have hy' : ‖y‖ ^ s ≤ 1 := Real.rpow_le_one (norm_nonneg _) hy h0.le
  have hl : e ^ b ≤ ‖x - y‖ ^ s :=
    (Real.rpow_le_rpow_of_exponent_ge he (min_le_right _ _) hs.2).trans
      (Real.rpow_le_rpow he.le ((min_le_left _ _).trans hxy) h0.le)
  have hq : e ^ b / 2 ≤ ‖x - y‖ ^ s - e ^ b / 4 * (‖x‖ ^ s + ‖y‖ ^ s) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hx' hy') (by positivity : 0 ≤ e ^ b / 4)
    linarith
  have hq' := mul_le_mul_of_nonneg_left hq hc.le
  have bern := one_add_mul_self_le_rpow_one_add
    (by linarith [norm_nonneg (x + y)] : -1 ≤ ‖x + y‖ / 2 - 1) h1
  rw [add_sub_cancel] at bern
  have ht : ‖x + y‖ / 2 ≤ 1 := by linarith [norm_add_le x y]
  have hs' : c * e ^ b / 2 ≤ b * (1 - ‖x + y‖ / 2) := by
    have := mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr ht)
    linarith
  have : c * e ^ b / b ≤ 2 - ‖x + y‖ := by
    rw [div_le_iff₀ hb]
    linarith
  linarith

theorem lp_modulus {ι : Type} {a b : ℝ} (ha : 1 < a) (s : ι → ℝ) (d : ι → ℕ)
    (hs : ∀ k, s k ∈ Icc a b) : Modulus (fun k => Space (s k) (d k)) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := lp_uniformly_convex (b := b) ha hε
  exact ⟨δ,hδ,fun k => h (s k) (hs k) (d k)⟩

theorem lp_strictly_convex {s : ℝ} (hs : 1 < s) (d : ℕ) : StrictConvexSpace ℝ (Space s d) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne h => ?_
  obtain ⟨δ,hδ,H⟩ := lp_uniformly_convex (b := s) hs (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith [H s ⟨le_rfl,le_rfl⟩ d x y hx.le hy.le le_rfl]

end Voting
