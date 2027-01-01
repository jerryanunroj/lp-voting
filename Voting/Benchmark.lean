import Voting.BinaryBudget

/-! Section 2.3. Equations (Ln) and (squares). Exact proportional-to-squares choice,
uniqueness, and the finite grid. -/
noncomputable section
namespace Voting
namespace Two

theorem necessary {p r D : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (ha : Test D p r) (hb : Test D (1-p) (1-r)) : factor p ≤ D := by
  unfold Test at ha hb
  rw [factor,div_le_iff₀ (denom_pos _)]
  linarith only [mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq)]

theorem unique {p r : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (hr : 0 ≤ r) (hs : r ≤ 1)
    (ha : Test (factor p) p r) (hb : Test (factor p) (1-p) (1-r)) : r = star p := by
  unfold Test at ha hb
  apply le_antisymm
  · rcases hq.eq_or_lt with e|e
    · rw [e]; norm_num [star]; exact hs
    rw [← star_exact] at ha
    exact (mul_le_mul_iff_right₀ (mul_pos two_pos (sub_pos.mpr e))).mp ha
  · rcases hp.eq_or_lt with e|e
    · rw [← e]; norm_num [star]; exact hr
    rw [← factor_flip p,← star_exact,star_flip,sub_sub_cancel] at hb
    linarith [(mul_le_mul_iff_right₀ (mul_pos two_pos e)).mp hb]

variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {a b : C}
    (p : Profile V C)

def squares (a b : C) : Lot C := (Lot.point a).mix (Lot.point b) (star (p.share b a))
  (star_nn _) (star_le _)

/-- Equation (squares). The proportional-to-squares lottery attains the optimum. -/
theorem exact_pair (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b) :
    General (factor (p.share b a)) p (squares p a b) := by
  have hp : 0 ≤ p.share b a := (voters V).law.nonneg _
  have hq : p.share b a ≤ 1 := (voters V).law.le_one _
  rw [binary_iff hab hall (factor_one hp hq)]
  have h1 : (squares p a b).w b = star (p.share b a) := by
    simp [squares,Lot.mix,Lot.point,hab]
  have h2 : (squares p a b).w a = star (p.share a b) := by
    rw [p.share_flip hab.symm,star_flip]
    linarith [pair_sum (squares p a b) hab hall]
  rw [h1,h2]
  refine ⟨(star_exact _).le,?_⟩
  rw [p.share_flip hab.symm,← factor_flip (p.share b a)]
  exact (star_exact _).le

/-- Equation (squares). No lottery does better on the line, and the optimum is unique. -/
theorem optimal_pair (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b)
    {D : ℝ} {P : Lot C} (h : ∀ (x : Scene p ℝ) (a : C), P.E x.cost ≤ D*x.cost a) :
    factor (p.share b a) ≤ D ∧ (D = factor (p.share b a) → P.w b = star (p.share b a)) := by
  have hp : 0 ≤ p.share b a := (voters V).law.nonneg _
  have hq : p.share b a ≤ 1 := (voters V).law.le_one _
  have h1 := midpoint hab hall (fun x => h x a)
  have h2 := midpoint hab.symm (fun c => (hall c).symm) (fun x => h x b)
  have hs := pair_sum P hab hall
  rw [p.share_flip hab.symm,show P.w a = 1-P.w b by linarith] at h2
  refine ⟨necessary hp hq h1 h2,?_⟩
  rintro rfl
  exact unique hp hq (P.nn _) (by linarith [P.nn a]) h1 h2

end Two

/-- The hardest split has `⌊n²/4⌋` in place of `n² s(1-s)`. -/
theorem binary_eq_floor {n : ℕ} (hn : 0 < n) :
    binary n = 1/(1-2*(((n^2/4 : ℕ):ℝ)/(n:ℝ)^2)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases Nat.even_or_odd n with h|h
  · rw [binary,ite_eq_left (Nat.even_iff.mp h)]
    obtain ⟨k,rfl⟩ := h
    rw [show (k+k)^2/4 = k^2 by rw [show (k+k)^2 = 4*k^2 by ring]; simp]
    have hk : (k:ℝ) ≠ 0 := by rintro e; simp [e] at hp
    push_cast
    field_simp
    norm_num
  · rw [binary,ite_eq_right (Nat.mod_two_not_eq_zero.mpr (Nat.odd_iff.mp h))]
    obtain ⟨k,rfl⟩ := h
    rw [show (2*k+1)^2/4 = k^2+k by rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]; omega]
    have h2 : (2*(k:ℝ)+1)^2+1 ≠ 0 := by positivity
    have h3 : (2*(k:ℝ)+1)^2 ≠ 0 := by positivity
    have h4 : 1-2*(((k:ℝ)^2+k)/(2*k+1)^2) = ((2*(k:ℝ)+1)^2-2*(k^2+k))/(2*k+1)^2 := by
      field_simp
    push_cast
    rw [h4,one_div_div,show (2*(k:ℝ)+1)^2-2*(k^2+k) = ((2*(k:ℝ)+1)^2+1)/2 by ring]
    field_simp
    ring

end Voting
