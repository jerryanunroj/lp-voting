import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Section 2.1. The space `ℓ_s^d` is `ℝ^d` with the `ℓ_s` norm. An exponent
below one is read as one, so that `Space s d` is a normed space for every
real `s`. All statements assume `1 ≤ s`, and `Space.dist_eq` then gives the
formula in the introduction of the paper. -/
noncomputable section
open scoped ENNReal
namespace Voting

/-- The exponent `max 1 s` as an extended nonnegative real. -/
def expo (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (max 1 s)

instance (s : ℝ) : Fact (1 ≤ expo s) :=
  ⟨by rw [expo,← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)⟩

theorem expo_toReal (s : ℝ) : (expo s).toReal = max 1 s :=
  ENNReal.toReal_ofReal (zero_le_one.trans (le_max_left _ _))
theorem expo_of {s : ℝ} (hs : 1 ≤ s) : (expo s).toReal = s := by
  rw [expo_toReal,max_eq_right hs]
theorem expo_two : expo 2 = 2 := by
  rw [expo,max_eq_right (by norm_num)]; norm_num

/-- `ℝ^d` with the `ℓ_s` norm, for `1 ≤ s < ∞`. -/
abbrev Space (s : ℝ) (d : ℕ) := PiLp (expo s) (fun _ : Fin d => ℝ)

namespace Space
variable {s : ℝ} {d : ℕ}

theorem norm_eq (hs : 1 ≤ s) (x : Space s d) : ‖x‖ = (∑ i, |x i| ^ s) ^ (1 / s) := by
  rw [PiLp.norm_eq_sum (by rw [expo_of hs]; linarith),expo_of hs]
  rfl

/-- The distance in the introduction of the paper. -/
theorem dist_eq (hs : 1 ≤ s) (x y : Space s d) :
    dist x y = (∑ i, |x i - y i| ^ s) ^ (1 / s) := by
  rw [dist_eq_norm,norm_eq hs]
  rfl

theorem norm_rpow (hs : 1 ≤ s) (x : Space s d) : ‖x‖ ^ s = ∑ i, |x i| ^ s := by
  rw [norm_eq hs,← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
    one_div_mul_cancel (by linarith),Real.rpow_one]

theorem dist_rpow (hs : 1 ≤ s) (x y : Space s d) :
    dist x y ^ s = ∑ i, |x i - y i| ^ s := by
  rw [dist_eq_norm,norm_rpow hs]
  rfl

/-- For `s = 2` this is the Euclidean space of Mathlib. -/
theorem euclidean (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (WithLp.toLp (expo 2) x.ofLp : Space 2 d) (WithLp.toLp (expo 2) y.ofLp) = dist x y := by
  rw [dist_eq (by norm_num),EuclideanSpace.dist_eq,Real.sqrt_eq_rpow]
  simp [Real.dist_eq]

/-- The line in every `ℓ_s^d` with `1 ≤ d`. -/
theorem line_dist (i : Fin d) (a b : ℝ) :
    dist (PiLp.single (expo s) i a : Space s d) (PiLp.single (expo s) i b) = dist a b := by
  rw [dist_eq_norm,← PiLp.single_sub,PiLp.norm_single,dist_eq_norm]

end Space
end Voting
