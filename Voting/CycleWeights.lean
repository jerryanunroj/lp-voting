import Voting.Cross

/-! The imbalance identity and the cyclic elimination in Section 7.3.
No sign assumption is made on the equalizer. -/
noncomputable section
open Finset
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Fintype C] (p : Profile V C) {a b c : C}

def score (i : C) := 3*firsts p i - n p + 2*imb p i

omit [Fintype C] in
theorem Three.scores (d : Three a b c) : score p a + score p b + score p c = 0 := by
  unfold score
  linarith [d.first_total p,d.imbalance p]

variable [Nonempty V] [Nonempty C]

theorem Three.norm (d : Three a b c) :
    equalizer p 2 a + equalizer p 2 b + equalizer p 2 c = 1 := by
  rw [← d.sum,eq_total]

omit [Nonempty C] in
theorem Three.eq2 (d : Three a b c) :
    n p*equalizer p 2 a - diff p a b*equalizer p 2 b - diff p a c*equalizer p 2 c =
      firsts p a + phi p 2 := by
  have h := eq_row p 2 a
  rw [H,d.sum,diff_self,rhs] at h
  linarith only [h]

/-- Equation (imbalance). -/
theorem Three.balance_eq (d : Three a b c) :
    3*phi p 2 = 2*(imb p a*equalizer p 2 a + imb p b*equalizer p 2 b +
      imb p c*equalizer p 2 c) := by
  have hb := d.rotate.eq2 p
  have hc := d.rotate.rotate.eq2 p
  rw [diff_flip p a b] at hb
  rw [diff_flip p a c,diff_flip p b c] at hc
  have rb := d.rotate.row_sum p
  have rc := d.rotate.rotate.row_sum p
  rw [diff_flip p a b] at rb
  rw [diff_flip p a c,diff_flip p b c] at rc
  linear_combination -d.eq2 p - hb - hc + n p * d.norm p - d.first_total p +
    equalizer p 2 a * d.row_sum p + equalizer p 2 b * rb + equalizer p 2 c * rc

/-- Equation (cycleweight). -/
theorem Three.cycle_weight (d : Three a b c) :
    n p*(3*equalizer p 2 a-1) = score p a +
      (cyclic p a b c-cyclic p a c b)*(equalizer p 2 b-equalizer p 2 c) := by
  unfold score
  linear_combination 3 * d.eq2 p + d.balance_eq p +
    equalizer p 2 b * d.cycle_diff p + equalizer p 2 c * d.swap.cycle_diff p +
    2 * imb p a * d.norm p

omit [Fintype C] [Nonempty C] [Nonempty V] in
private theorem eliminate {r s n x y z u v w : ℝ} (ht : r+s = n) (hp : x+y+z = 1)
    (hu : u+v+w = 0)
    (hx : n*(3*x-1) = u+(r-s)*(y-z)) (hy : n*(3*y-1) = v+(r-s)*(z-x))
    (hz : n*(3*z-1) = w+(r-s)*(x-y)) :
    2*(n^2-r*s)*(x-y) = r*u-s*v := by
  subst n
  linear_combination (r+s)/2 * hx - (r+s)/2 * hy - (r-s)/2 * hz +
    (r+s)*(r-s)/2 * hp - (r-s)/2 * hu

/-- Equation (compare). -/
theorem Three.compare (d : Three a b c) :
    2*(n p^2-cyclic p a b c*cyclic p a c b)*(equalizer p 2 a-equalizer p 2 b) =
      cyclic p a b c*score p a - cyclic p a c b*score p b := by
  have hb := d.rotate.cycle_weight p
  have hc := d.rotate.rotate.cycle_weight p
  rw [cyclic_rot p (a := a),← cyclic_rot p (a := b)] at hb
  rw [← cyclic_rot p (a := c),cyclic_rot p (a := a)] at hc
  exact eliminate (d.total p) (d.norm p) (d.scores p) (d.cycle_weight p) hb hc

omit [Fintype C] [Nonempty C] in
theorem Three.den_pos (d : Three a b c) :
    0 < 2*(n p^2-cyclic p a b c*cyclic p a c b) := by
  have h := congrArg (fun z : ℝ => z^2) (d.total p)
  linarith [sq_nonneg (cyclic p a b c - cyclic p a c b),sq_pos_of_pos (npos p)]

end Voting.Tri
