import Voting.Example
import Voting.SmallWitness

/-! Appendix F.2. Multipliers for the three binary inequalities. The benchmark exceeds
two by a constant independent of the number of voters and candidates. -/
noncomputable section
namespace Voting
namespace Example
open Label

def left (x y z : ℝ) := x * (x+y+z) * (y+z)
def right (x y z : ℝ) :=
  (y^2 + z*(x+y+z)) * (y+z) + x*(x+z) * (x+z) + x*y * (x+y)

def J (x b a : ℝ) := 83 * left x b a - 42 * right x b a

theorem factor (b a : ℝ) :
    J b b a = (b-3*a)*(14*a^2+33*a*b-2*b^2) := by
  unfold J left right
  ring

theorem increment (b a : ℝ) :
    J (b+1) b a - J b b a = 42*(3*a*b-2*b-1)-(3*b+a+1)*(b+a) := by
  unfold J left right
  ring

private theorem base {y z : ℝ} (hy : 3*z ≤ y) (hu : y ≤ 6*z) :
    42 * right y y z ≤ 83 * left y y z := by
  apply sub_nonneg.mp
  rw [← J,factor]
  have hp : 0 ≤ y := by linarith
  have hn : 0 ≤ z := by linarith
  exact mul_nonneg (sub_nonneg.mpr hy) (by
    linarith [mul_le_mul_of_nonneg_left hu hp,mul_nonneg hn hp,sq_nonneg z])

private theorem more {y z : ℝ} (hz : 1 ≤ z) (hy : 3*z ≤ y) (hu : y ≤ 6*z) :
    42 * right (y+1) y z ≤ 83 * left (y+1) y z := by
  have ha : 0 ≤ y := by linarith
  have hb : (3*y+z+1)*(y+z) ≤ (20*z)*(4*y/3) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hc : 2*y+1 ≤ 7*y*z/3 := by linarith [mul_le_mul_of_nonneg_left hz ha]
  have hd : 0 ≤ J y y z := sub_nonneg.mpr (base hy hu)
  apply sub_nonneg.mp
  rw [← J]
  linarith only [increment y z,hb,hc,hd,mul_nonneg ha (show 0 ≤ z by linarith)]

theorem lower {x y z : ℕ} [Nonempty (Person x y z)] {L : ℝ}
    (hz : 1 ≤ z) (hy : 3*z ≤ y) (hu : y ≤ 6*z) (hx : x = y ∨ x = y+1)
    {P : Lot Label} (h : General (1+2*L) (election x y z) P) : 42 ≤ 83*L := by
  let X := (x:ℝ)
  let Y := (y:ℝ)
  let Z := (z:ℝ)
  have z1 : 1 ≤ Z := by dsimp [X,Y,Z]; exact_mod_cast hz
  have y1 : 3*Z ≤ Y := by dsimp [X,Y,Z]; exact_mod_cast hy
  have y2 : Y ≤ 6*Z := by dsimp [X,Y,Z]; exact_mod_cast hu
  have x1 : X = Y ∨ X = Y+1 := by dsimp [X,Y,Z]; exact_mod_cast hx
  have hx' : 0 < X := by rcases x1 with e|e <;> linarith
  have hy' : 0 < Y := by linarith
  have hz' : 0 < Z := by linarith
  have hright : 0 < right X Y Z := by unfold right; positivity
  have hc : 42*right X Y Z ≤ 83*left X Y Z := by
    rcases x1 with e|e
    · rw [e]; exact base y1 y2
    · rw [e]; exact more z1 y1 y2
  have hm (b : Label) :
      (Y^2 + Z*(X+Y+Z))*entry x y z A b + (X*(X+Z))*entry x y z B b +
      (X*Y)*entry x y z C b = left X Y Z := by
    cases b <;> simp only [entry,X,Y,Z,left] <;> ring
  have hh := P.congr hm
  simp only [Lot.add,Lot.mul,Lot.const] at hh
  have ha := bounds x y z h A
  have hb := bounds x y z h B
  have hd := bounds x y z h C
  have he : left X Y Z ≤ L * right X Y Z := by
    simp only [denom] at ha hb hd
    have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ Y^2+Z*(X+Y+Z) by positivity)
    have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ X*(X+Z) by positivity)
    have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ X*Y by positivity)
    unfold right
    unfold X Y Z at *
    linarith only [ha',hb',hd',hh]
  apply (mul_le_mul_iff_left₀ hright).mp
  linarith only [hc,he]

end Example

theorem Scope.met.lower {S : Scope} {n : ℕ} {D : ℝ} (h : S.met D)
    (hn : 7 ≤ n) (hs : S.ok n 3) : 2+1/83 ≤ D := by
  let z := n/7
  let y := (n-z)/2
  let x := n-z-y
  have hz : 1 ≤ z := by unfold z; omega
  have hy : 3*z ≤ y := by unfold y z; omega
  have hu : y ≤ 6*z := by unfold y z; omega
  have hx : x = y ∨ x = y+1 := by unfold x y; omega
  have hn' : x+y+z = n := by unfold x y z; omega
  let _ : Nonempty (Example.Person x y z) := ⟨.inr (.inr ⟨0,hz⟩)⟩
  have hi : S.good (Example.Person x y z) Example.Label := by
    unfold Scope.good
    rwa [Example.card,Example.size,hn']
  obtain ⟨P,hP⟩ := h _ _ (Example.election x y z) hi
  have he : 1+2*((D-1)/2) = D := by ring
  rw [← he] at hP
  linarith [Example.lower hz hy hu hx hP]

/-- The metric lower bound of Appendix F.2. -/
theorem large_metric {n m : ℕ} (h : (7 ≤ n ∧ 3 ≤ m) ∨ (3 ≤ n ∧ 4 ≤ m)) :
    2+1/83 ≤ DMetNM n m := by
  by_cases hv : 7 ≤ n
  · exact NM.le_dm fun _ hd => ((Exact.met_iff _ _ _).mp hd).lower hv ⟨rfl,by omega⟩
  linarith [Cert.four_small (n := n) (m := m) (by omega) (by omega) (by omega)]

end Voting
