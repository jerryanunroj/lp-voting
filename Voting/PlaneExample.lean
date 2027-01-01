import Voting.Model

/-! Section 6, Theorem 3(b). Three realizations of the same 51 ballots in the Euclidean
plane show that every lottery has distortion at least `2 + 23/10633 > 2.00216` in the plane
for this profile. The candidates `A`, `B`, `C` are `0`, `1`, `2`, and so are the voter
groups `X`, `Y`, `Z`, of sizes 25, 24, 2 with the orders `ACB`, `BCA`, `CBA`. -/
noncomputable section
open Finset
namespace Voting
namespace Plane

/-- The group of a voter: 25 voters in `X`, 24 in `Y` and 2 in `Z`. -/
def group (i : Fin 51) : Fin 3 := if i.val < 25 then 0 else if i.val < 49 then 1 else 2

/-- The orders `ACB`, `BCA`, `CBA` of the three groups. -/
def order : Fin 3 → Fin 3 → ℕ := ![![0,2,1],![2,0,1],![2,1,0]]

/-- The profile of 51 ballots. -/
def ballots : Profile (Fin 51) (Fin 3) where
  rank i := order (group i)
  inj i := by
    have h : ∀ g, Function.Injective (order g) := by decide
    exact h _

theorem sum_group (f : Fin 3 → ℝ) : ∑ i, f (group i) = 25*f 0 + 24*f 1 + 2*f 2 := by
  have h0 (i : Fin 25) : group (Fin.castAdd (24+2) i) = 0 := by
    simp [group]
  have h1 (i : Fin 24) : group (Fin.natAdd 25 (Fin.castAdd 2 i)) = 1 := by
    have := i.isLt
    simp only [group,Fin.val_natAdd,Fin.val_castAdd]
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  have h2 (i : Fin 2) : group (Fin.natAdd 25 (Fin.natAdd 24 i)) = 2 := by
    simp only [group,Fin.val_natAdd]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  change ∑ i : Fin (25+(24+2)), f (group i) = _
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [h0,h1,h2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- The point of the Euclidean plane with coordinates `a` and `b`. -/
def pt (a b : ℝ) : Space 2 2 := WithLp.toLp (expo 2) ![a,b]

theorem dist_pt (a b c d : ℝ) : dist (pt a b) (pt c d) = √((a-c)^2 + (b-d)^2) := by
  rw [Space.dist_eq (by norm_num),Real.sqrt_eq_rpow]
  simp [pt,Fin.sum_univ_two]

theorem dist_pt_of {a b c d r : ℝ} (hr : 0 ≤ r) (h : (a-c)^2 + (b-d)^2 = r^2) :
    dist (pt a b) (pt c d) = r := by
  rw [dist_pt,h,Real.sqrt_sq hr]

/-- A realization in which each group stands at one point, from its table of distances. -/
def scene (v z : Fin 3 → Space 2 2) (t : Fin 3 → Fin 3 → ℝ)
    (hd : ∀ g c, dist (v g) (z c) = t g c)
    (ht : ∀ g b c, order g b ≤ order g c → t g b ≤ t g c) : Scene ballots (Space 2 2) where
  v i := v (group i)
  z := z
  comp i b c h := by
    rw [hd,hd]
    exact ht _ _ _ h

theorem scene_cost {v z : Fin 3 → Space 2 2} {t : Fin 3 → Fin 3 → ℝ} (hd ht) (c : Fin 3) :
    51 * (scene v z t hd ht).cost c = 25*t 0 c + 24*t 1 c + 2*t 2 c := by
  rw [← sum_group fun g => t g c]
  simp only [Scene.cost,Lot.E,voters,scene,hd,← mul_sum,Fintype.card_fin]
  rw [← mul_assoc]
  norm_num

/-- The height of `Z` in realization II. -/
def height : ℝ := -√33/16
/-- The distance `τ_A` from `Z` to `A` in realization II. -/
def tauA : ℝ := dist (pt 1 height) (pt 2 (2*√3))

theorem sq_three : √3^2 = 3 := Real.sq_sqrt (by norm_num)
theorem sq_thirty_three : √33^2 = 33 := Real.sq_sqrt (by norm_num)

theorem sqrt_mul : √3 * √33 = 3*√11 := by
  rw [show (33:ℝ) = 3*11 by norm_num,Real.sqrt_mul (by norm_num),← mul_assoc,
    Real.mul_self_sqrt (by norm_num)]

/-- The comparison of squares displayed in the paper, with `τ_B = 17/16`. -/
theorem tauA_sq : tauA^2 - (17/16 + 26/9)^2 = (243*√11 - 805)/324 := by
  rw [tauA,dist_pt,Real.sq_sqrt (by positivity),height]
  linear_combination 4*sq_three + sq_thirty_three/256 + sqrt_mul/4

/-- The key inequality `τ_A - τ_B > 26/9`. -/
theorem tauA_gt : 17/16 + 26/9 < tauA := by
  have h : (805:ℝ)/243 < √11 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
  linarith [tauA_sq]

/-- With `Z` at the midpoint of `B` and `C` the difference `τ_A - τ_B` is `√13 - 1`. -/
theorem midpoint_difference :
    dist (pt 1 0) (pt 2 (2*√3)) - dist (pt 1 0) (pt 0 0) = √13 - 1 := by
  have h : ((1:ℝ)-2)^2 + (0-2*√3)^2 = 13 := by linear_combination 4*sq_three
  have h' : dist (pt 1 0) (pt 0 0) = 1 := dist_pt_of zero_le_one (by norm_num)
  rw [h',dist_pt,h]

/-- The difference at the midpoint is too small for the weights 18, 9, 8. -/
theorem midpoint_small : √13 - 1 < 26/9 := by
  have h : √13 < 35/9 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- With `Z` at the midpoint the weights 18, 9, 8 give a bound below two: the cost of `A`
is less than twice the total `1310 + 18 τ_B` of the best costs, where `τ_B = 1`. -/
theorem midpoint_below_two : 2590 + 18*√13 < 2*(1310 + 18*1) := by
  have h : √13 < 11/3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- Realization I: `A = X = 0`, `Y = Z = 1`, `B = C = 2`. -/
def sceneI : Scene ballots (Space 2 2) :=
  scene ![pt 0 0,pt 1 0,pt 1 0] ![pt 0 0,pt 2 0,pt 2 0] ![![0,2,2],![1,1,1],![1,1,1]]
    (by
      intro g c
      fin_cases g <;> fin_cases c <;> exact dist_pt_of (by norm_num) (by norm_num))
    (by
      intro g b c
      fin_cases g <;> fin_cases b <;> fin_cases c <;> simp [order])

/-- Realization II: `B = Y = (0,0)`, `C = (2,0)`, `A = (2,2√3)`, `X = (1,√3)` and
`Z = (1,-√33/16)`. -/
def sceneII : Scene ballots (Space 2 2) :=
  scene ![pt 1 √3,pt 0 0,pt 1 height] ![pt 2 (2*√3),pt 0 0,pt 2 0]
    ![![2,2,2],![4,0,2],![tauA,17/16,17/16]]
    (by
      have h := sq_three
      have h' := sq_thirty_three
      intro g c
      fin_cases g <;> fin_cases c
      · exact dist_pt_of (by norm_num) (by dsimp; linear_combination h)
      · exact dist_pt_of (by norm_num) (by dsimp; linear_combination h)
      · exact dist_pt_of (by norm_num) (by dsimp; linear_combination h)
      · exact dist_pt_of (by norm_num) (by dsimp; linear_combination 4*h)
      · exact dist_pt_of (by norm_num) (by norm_num)
      · exact dist_pt_of (by norm_num) (by norm_num)
      · rfl
      · exact dist_pt_of (by norm_num) (by simp [height]; linear_combination h'/256)
      · exact dist_pt_of (by norm_num) (by simp [height]; linear_combination h'/256))
    (by
      have h : (17:ℝ)/16 ≤ tauA := by linarith [tauA_gt]
      intro g b c
      fin_cases g <;> fin_cases b <;> fin_cases c <;> simp [order,h]
      norm_num)

/-- Realization III on a line: `A = -2`, `X = -1`, `C = Z = 0`, `Y = 1`, `B = 2`. -/
def sceneIII : Scene ballots (Space 2 2) :=
  scene ![pt (-1) 0,pt 1 0,pt 0 0] ![pt (-2) 0,pt 2 0,pt 0 0] ![![1,3,1],![3,1,1],![2,2,0]]
    (by
      intro g c
      fin_cases g <;> fin_cases c <;> exact dist_pt_of (by norm_num) (by norm_num))
    (by
      intro g b c
      fin_cases g <;> fin_cases b <;> fin_cases c <;> simp [order])

/-- Row I of the matrix of total distances. -/
theorem costI : 51*sceneI.cost 0 = 26 ∧ 51*sceneI.cost 1 = 76 ∧ 51*sceneI.cost 2 = 76 := by
  refine ⟨?_,?_,?_⟩ <;> rw [sceneI,scene_cost] <;> simp <;> norm_num

/-- Row II of the matrix of total distances. -/
theorem costII : 51*sceneII.cost 0 = 146 + 2*tauA ∧ 51*sceneII.cost 1 = 50 + 2*(17/16) ∧
    51*sceneII.cost 2 = 98 + 2*(17/16) := by
  refine ⟨?_,?_,?_⟩ <;> rw [sceneII,scene_cost] <;> simp <;> norm_num

/-- Row III of the matrix of total distances. -/
theorem costIII : 51*sceneIII.cost 0 = 101 ∧ 51*sceneIII.cost 1 = 103 ∧
    51*sceneIII.cost 2 = 49 := by
  refine ⟨?_,?_,?_⟩ <;> rw [sceneIII,scene_cost] <;> simp <;> norm_num

/-- With the weights 18, 9, 8 every candidate has total cost at least `2642 + 18 τ_B`. -/
theorem weighted_cost (c : Fin 3) : 2642 + 18*(17/16) ≤
    51*(18*sceneI.cost c + 9*sceneII.cost c + 8*sceneIII.cost c) := by
  obtain ⟨a,b,d⟩ := costI
  obtain ⟨a',b',d'⟩ := costII
  obtain ⟨a'',b'',d''⟩ := costIII
  have h := tauA_gt
  fin_cases c <;> dsimp <;> linarith

end Plane

/-- Theorem 3(b): a profile of 51 ballots on three candidates for which no lottery has
distortion below `2 + 23/10633` in the Euclidean plane. -/
theorem plane_example : ∃ p : Profile (Fin 51) (Fin 3), ∀ (D : ℝ) (P : Lot (Fin 3)),
    (∀ (x : Scene p (Space 2 2)) a, P.E x.cost ≤ D * x.cost a) → 2 + 23/10633 ≤ D := by
  refine ⟨Plane.ballots,fun D P h => ?_⟩
  have h1 := h Plane.sceneI 0
  have h2 := h Plane.sceneII 1
  have h3 := h Plane.sceneIII 2
  have hP := P.ge Plane.weighted_cost
  rw [P.mul,P.add,P.add,P.mul,P.mul,P.mul] at hP
  have e1 : Plane.sceneI.cost 0 = 26/51 := by linarith [Plane.costI.1]
  have e2 : Plane.sceneII.cost 1 = (50 + 2*(17/16))/51 := by linarith [Plane.costII.2.1]
  have e3 : Plane.sceneIII.cost 2 = 49/51 := by linarith [Plane.costIII.2.2]
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  change _ ≤ 51*(18*P.E Plane.sceneI.cost + 9*P.E Plane.sceneII.cost +
    8*P.E Plane.sceneIII.cost) at hP
  linarith

theorem plane_number : (2.00216 : ℝ) < 2 + 23/10633 := by norm_num

end Voting
