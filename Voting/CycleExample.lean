import Voting.CycleExampleGraph
import Voting.UniformConvex
import Voting.Realize
import Voting.CityBlock
import Mathlib.Analysis.Convex.StrictConvexBetween

/-! Section 2.2. For the Condorcet cycle the optimal distortion is exactly two in general
metric spaces and in `ℓ_1`, and strictly below two in `ℓ_s` for `1 < s < ∞`. The uniform
lottery is optimal in each case. -/
noncomputable section
open Set
namespace Voting
namespace Condorcet

section
variable {X : Type} [MetricSpace X] (x : Scene profile X)

theorem first_bound {D : ℝ} (h : T x 0 + T x 1 + T x 2 ≤ 3*D*T x 0) :
    (voters Label).E x.cost ≤ D * x.cost 0 := by
  rw [uniform_E]
  simp only [total_eq] at h
  linarith

/-- A bound with comparator `A` for all realizations of a class closed under cyclic
relabeling gives the bound for every comparator. -/
theorem any_comparator {D : ℝ} {a : Label}
    (h : (voters Label).E (shift x a).cost ≤ D * (shift x a).cost 0) :
    (voters Label).E x.cost ≤ D * x.cost a := by
  rwa [shift_uniform,shift_cost,zero_add] at h

/-- Cost ratio two at any comparator forces the distances of Figure 1(a), up to scale and a
cyclic relabeling. In particular two voters are distinct midpoints of the same pair of
candidates and have different distances to the third candidate. -/
theorem equality_midpoints (a : Label) (h0 : 0 < x.cost a)
    (he : (voters Label).E x.cost = 2 * x.cost a) :
    ∃ r > 0, x.v a = x.z a ∧ dist (x.z a) (x.z (a+1)) = r ∧ dist (x.z a) (x.z (a+2)) = r ∧
      (∀ i, i ≠ a → dist (x.v i) (x.z a) = r/2 ∧ dist (x.v i) (x.z (a+2)) = r/2) ∧
      dist (x.v (a+1)) (x.z (a+1)) = r/2 ∧ dist (x.v (a+2)) (x.z (a+1)) = 3*r/2 ∧
      x.v (a+1) ≠ x.v (a+2) := by
  have ht : 0 < T (shift x a) 0 := by
    rw [total_eq,shift_cost,zero_add]
    linarith
  have hs : T (shift x a) 1 + T (shift x a) 2 - 2*T (shift x a) 0 = 3*T (shift x a) 0 := by
    rw [← shift_uniform x a,uniform_E] at he
    simp only [total_eq]
    rw [← zero_add a,← shift_cost,zero_add] at he
    linarith
  obtain ⟨hr,h1,h2,h3,h4,h5,h6,h7,h8⟩ := equality (shift x a) ht hs
  simp only [d,side,shift,add_comm _ a,add_zero] at hr h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨_,hr,dist_eq_zero.mp h2,h1,rfl,?_,h7,h8,fun e => ?_⟩
  · intro i hi
    have hc : ∀ i a : Label, i ≠ a → i = a+1 ∨ i = a+2 := by decide
    rcases hc i a hi with rfl | rfl
    · exact ⟨h3,h5⟩
    · exact ⟨h4,h6⟩
  · rw [e,h8] at h7
    linarith
end

/-- In a strictly convex space the midpoint of two points is unique. -/
theorem midpoint_unique {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] {a c u v : X} (hu : dist u a = dist a c / 2)
    (hu' : dist u c = dist a c / 2) (hv : dist v a = dist a c / 2)
    (hv' : dist v c = dist a c / 2) : u = v :=
  (eq_midpoint_of_dist_eq_half ((dist_comm _ _).trans hu) hu').trans
    (eq_midpoint_of_dist_eq_half ((dist_comm _ _).trans hv) hv').symm

/-- Two points of `ℓ_s^d` have a unique midpoint when `1 < s`. -/
theorem lp_midpoint_unique {s : ℝ} (hs : 1 < s) {d : ℕ} {a c u v : Space s d}
    (hu : dist u a = dist a c / 2) (hu' : dist u c = dist a c / 2)
    (hv : dist v a = dist a c / 2) (hv' : dist v c = dist a c / 2) : u = v :=
  have := lp_strictly_convex hs d
  midpoint_unique hu hu' hv hv'

/-- The graph of Figure 1(a) has no isometric copy in a strictly convex space. -/
theorem graph_not_convex {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] (f : Node → X) : ¬ Isometry f := by
  intro hf
  obtain ⟨hne,h,hm,_⟩ := two_midpoints
  have half (i : Label) (hi : i ≠ 0) :
      dist (f (scene.v i)) (f (scene.z 0)) = dist (f (scene.z 0)) (f (scene.z 2)) / 2 ∧
      dist (f (scene.v i)) (f (scene.z 2)) = dist (f (scene.z 0)) (f (scene.z 2)) / 2 := by
    simp only [hf.dist_eq]
    rw [h]
    exact hm i hi
  obtain ⟨h1,h2⟩ := half 1 (by decide)
  obtain ⟨h3,h4⟩ := half 2 (by decide)
  exact hne (hf.injective (midpoint_unique h1 h2 h3 h4))

/-- The graph of Figure 1(a) has no realization in `ℓ_s` with `1 < s`. -/
theorem graph_not_lp {s : ℝ} (hs : 1 < s) (d : ℕ) (f : Node → Space s d) : ¬ Isometry f :=
  have := lp_strictly_convex hs d
  graph_not_convex f

/-! The lower bound in general metric spaces. -/

/-- The totals in the table. -/
theorem graph_totals : T scene 0 = 1 ∧ T scene 1 = 3 ∧ T scene 2 = 2 := by
  have h (i a : Label) : d scene i a = matrix i a := dist_matrix i a
  simp only [T,h]
  norm_num [matrix]

theorem graph_ratio : 0 < scene.cost 0 ∧ (voters Label).E scene.cost = 2 * scene.cost 0 := by
  obtain ⟨h0,h1,h2⟩ := graph_totals
  rw [total_eq] at h0 h1 h2
  rw [uniform_E]
  constructor <;> linarith

/-! Compactness. -/

/-- The total cost of a candidate in a table of distances. -/
def total (M : Label → Label → ℝ) (a : Label) := M 0 a + M 1 a + M 2 a

theorem continuous_total (a : Label) : Continuous fun M => total M a := by
  unfold total
  fun_prop

/-- Tables of realizations in `ℓ_s` with `s ∈ [α,β]` and total cost one of `A`. -/
def normalized (α β : ℝ) : Set (Label → Label → ℝ) :=
  {M | M ∈ closure (lpTables (Icc α β) profile) ∧ total M 0 = 1}

/-- Every normalized limit of tables is realized in a strictly convex space. -/
theorem normalized_scene {α β : ℝ} (hα : 1 < α) {M : Label → Label → ℝ}
    (hM : M ∈ normalized α β) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : StrictConvexSpace ℝ X)
      (x : Scene profile X), (∀ v c, d x v c = M v c) ∧ T x 0 = 1 := by
  obtain ⟨X,i1,i2,i3,x,hx⟩ := closure_convex hα hM.1
  have h (v c) : d x v c = M v c := hx v c
  refine ⟨X,i1,i2,i3,x,h,?_⟩
  simp only [T,h]
  exact hM.2

theorem compact_normalized {α β : ℝ} (hα : 1 < α) : IsCompact (normalized α β) := by
  apply (isCompact_closedBall (0 : Label → Label → ℝ) 3).of_isClosed_subset
  · exact isClosed_closure.inter (isClosed_eq (continuous_total 0) continuous_const)
  intro M hM
  obtain ⟨X,_,_,_,x,hx,ht⟩ := normalized_scene hα hM
  obtain ⟨hv,hc⟩ := normalized_bounds x ht
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro v
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro c
  have h0 : 0 ≤ d x v c := dist_nonneg
  rw [← hx v c,Real.norm_eq_abs,abs_of_nonneg h0]
  have h1 := hv v
  have h2 := hc c
  unfold d side at *
  linarith [dist_triangle (x.v v) (x.z 0) (x.z c)]

/-- Multiplying all locations by a number. -/
def scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Scene profile X) (t : ℝ) :
    Scene profile X where
  v i := t • x.v i
  z a := t • x.z a
  comp i a b h := by
    rw [dist_smul₀,dist_smul₀]
    exact mul_le_mul_of_nonneg_left (x.comp i a b h) (norm_nonneg t)

theorem scale_total {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Scene profile X)
    {t : ℝ} (ht : 0 ≤ t) (a : Label) : T (scale x t) a = t * T x a := by
  simp only [T,d,scale,dist_smul₀,Real.norm_of_nonneg ht]
  ring

end Condorcet
open Voting.Condorcet

/-- Section 2.2. The uniform lottery guarantees distortion two in every metric space. -/
theorem cycle_metric : General 2 profile (voters Label) := by
  intro X _ x a
  obtain ⟨h1,h2,h3,h4⟩ := chain (shift x a)
  exact any_comparator x (first_bound _ (by linarith))

/-- Section 2.2. Two is the optimal distortion of the Condorcet cycle in general metric
spaces. -/
theorem cycle_metric_optimal : IsLeast {D | ∃ P, General D profile P} 2 := by
  refine ⟨⟨_,cycle_metric⟩,?_⟩
  rintro D ⟨P,h⟩
  obtain ⟨h0,he⟩ := graph_ratio
  exact le_of_mul_le_mul_right (he.symm.trans_le (uniform_general h _ scene 0)) h0

/-- Section 2.2. In a strictly convex space the uniform lottery never costs exactly twice a
positive cost. -/
theorem cycle_no_equality {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [StrictConvexSpace ℝ X] (x : Scene profile X) (a : Label) (h : 0 < x.cost a) :
    (voters Label).E x.cost < 2 * x.cost a := by
  refine lt_of_le_of_ne (cycle_metric X x a) fun he => ?_
  obtain ⟨r,_,_,_,hr,hm,_,_,hne⟩ := equality_midpoints x a h he
  have hs : ∀ a : Label, a+1 ≠ a ∧ a+2 ≠ a := by decide
  obtain ⟨h1,h2⟩ := hm _ (hs a).1
  obtain ⟨h3,h4⟩ := hm _ (hs a).2
  rw [← hr] at h1 h2 h3 h4
  exact hne (midpoint_unique h1 h2 h3 h4)

namespace Condorcet

/-- The compactness step. The cost ratios of the uniform lottery stay away from two. -/
theorem compact_gap {α β : ℝ} (hα : 1 < α) :
    ∃ D : ℝ, D < 2 ∧ ∀ M ∈ normalized α β, total M 0 + total M 1 + total M 2 ≤ 3*D := by
  by_cases h : (normalized α β).Nonempty
  · have hc : Continuous fun M => total M 0 + total M 1 + total M 2 :=
      ((continuous_total 0).add (continuous_total 1)).add (continuous_total 2)
    obtain ⟨M,hM,hm⟩ := (compact_normalized hα).exists_isMaxOn h hc.continuousOn
    obtain ⟨X,_,_,_,x,hx,ht⟩ := normalized_scene hα hM
    have hs := cycle_no_equality x 0 (by linarith [total_eq x 0])
    have he (a) : total M a = 3 * x.cost a := by
      rw [← total_eq]
      simp only [T,hx,total]
    rw [uniform_E] at hs
    refine ⟨(total M 0 + total M 1 + total M 2) / 3,?_,fun N hN => ?_⟩
    · linarith [he 0,he 1,he 2,total_eq x 0]
    · have : total N 0 + total N 1 + total N 2 ≤ total M 0 + total M 1 + total M 2 := hm hN
      linarith
  · exact ⟨1,by norm_num,fun M hM => (h ⟨M,hM⟩).elim⟩

end Condorcet

/-- Section 2.2. The uniform lottery beats two in `ℓ_s` for all exponents in a compact
interval above one at once. -/
theorem cycle_improves {α β : ℝ} (hα : 1 < α) :
    ∃ D : ℝ, D < 2 ∧ Across (Icc α β) D profile (voters Label) := by
  obtain ⟨D,hD,h⟩ := compact_gap (β := β) hα
  refine ⟨D,hD,fun s hs d x a => any_comparator x (first_bound _ ?_)⟩
  let y := shift x a
  change T y 0 + T y 1 + T y 2 ≤ 3*D*T y 0
  have h0 : 0 ≤ T y 0 := by
    rw [total_eq]
    linarith [y.nn 0]
  obtain he | ht := h0.eq_or_lt
  · obtain ⟨h1,h2,h3,h4⟩ := chain y
    rw [← he,mul_zero]
    linarith
  · let w := scale y (T y 0)⁻¹
    have hw (b) : total (Condorcet.d w) b = (T y 0)⁻¹ * T y b := scale_total y (inv_nonneg.mpr h0) b
    have hn := h (Condorcet.d w)
      ⟨subset_closure ⟨s,hs,d,w,fun _ _ => rfl⟩,(hw 0).trans (inv_mul_cancel₀ ht.ne')⟩
    rw [hw,hw,hw,← mul_add,← mul_add,inv_mul_le_iff₀ ht,mul_comm (T y 0)] at hn
    exact hn

namespace Condorcet

/-- A guarantee in some `ℓ_s` is at least one. -/
theorem one_le {s D : ℝ} {P : Lot Label} (h : InLp s D profile P) : 1 ≤ D := by
  let x : Scene profile (Space s 1) :=
    ⟨fun _ => PiLp.single (expo s) 0 1,fun _ => PiLp.single (expo s) 0 0,fun _ _ _ _ => le_rfl⟩
  have hx (a) : x.cost a = 1 := by
    simp only [Scene.cost,x,Space.line_dist,Lot.const]
    simp
  have hh := h 1 x 0
  rwa [P.congr hx,Lot.const,hx,mul_one] at hh

end Condorcet

/-- Section 2.2. In `ℓ_s` with `1 < s` the optimal distortion of the Condorcet cycle is
attained by the uniform lottery and is strictly below two. -/
theorem cycle_lp_optimal {s : ℝ} (hs : 1 < s) :
    ∃ D : ℝ, D < 2 ∧ IsLeast {D | ∃ P, InLp s D profile P} D ∧
      InLp s D profile (voters Label) := by
  obtain ⟨H,hH,h⟩ := cycle_improves (β := s) hs
  let S := {D | ∃ P, InLp s D profile P}
  have hb : BddBelow S := ⟨1,fun _ ⟨_,hP⟩ => one_le hP⟩
  have hm : H ∈ S := ⟨_,h s ⟨le_rfl,le_rfl⟩⟩
  have hu : InLp s (sInf S) profile (voters Label) := by
    intro d x a
    obtain he | hc := (x.nn a).eq_or_lt
    · have hh := h s ⟨le_rfl,le_rfl⟩ d x a
      rw [← he,mul_zero] at hh ⊢
      exact hh
    · rw [← div_le_iff₀ hc]
      refine le_csInf ⟨H,hm⟩ ?_
      rintro D ⟨P,hP⟩
      exact (div_le_iff₀ hc).mpr (uniform_lp hP d x a)
  exact ⟨sInf S,(csInf_le hb hm).trans_lt hH,⟨⟨_,hu⟩,fun D hD => csInf_le hb hD⟩,hu⟩

/-! The city-block distance. -/
namespace Condorcet
open CityBlock

/-- The points given for `p = 1`. The candidates are the standard unit vectors, voter 1 is at
`A`, voter 2 at the origin and voter 3 at `(1,0,1)`. -/
def cityAt : Node → Space 1 3
  | .A => pt 1 0 0
  | .B => pt 0 1 0
  | .C => pt 0 0 1
  | .second => pt 0 0 0
  | .third => pt 1 0 1

/-- The points realize the graph with all distances doubled. -/
theorem city_dist (x y : Node) : dist (cityAt x) (cityAt y) = 2 * dist x y := by
  change _ = 2 * ((Node.steps x y : ℝ) / 2)
  cases x <;> cases y <;> simp only [cityAt,dist_pt] <;> norm_num [Node.steps,Node.edge]

/-- The realization of the Condorcet cycle in `ℓ_1^3`. -/
def cityScene : Scene profile (Space 1 3) where
  v i := cityAt (voterAt i)
  z a := cityAt (candidateAt a)
  comp i a b h := by
    rw [city_dist,city_dist]
    exact mul_le_mul_of_nonneg_left (scene.comp i a b h) (by norm_num)

theorem city_points :
    cityScene.z 0 = pt 1 0 0 ∧ cityScene.z 1 = pt 0 1 0 ∧ cityScene.z 2 = pt 0 0 1 ∧
      cityScene.v 0 = pt 1 0 0 ∧ cityScene.v 1 = pt 0 0 0 ∧ cityScene.v 2 = pt 1 0 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem city_d (i a : Label) : d cityScene i a = 2 * matrix i a :=
  (city_dist _ _).trans (congrArg (2 * ·) (dist_matrix i a))

/-- Voters 2 and 3 are midpoints of `A` and `C`, at distances one and three from `B`. -/
theorem city_midpoints :
    dist (cityScene.z 0) (cityScene.z 2) = 2 ∧
      (d cityScene 1 0 = 1 ∧ d cityScene 1 2 = 1) ∧
      (d cityScene 2 0 = 1 ∧ d cityScene 2 2 = 1) ∧
      d cityScene 1 1 = 1 ∧ d cityScene 2 1 = 3 := by
  refine ⟨?_,?_⟩
  · have h : dist (candidateAt 0) (candidateAt 2) = 1 := two_midpoints.2.1
    change dist (cityAt (candidateAt 0)) (cityAt (candidateAt 2)) = 2
    rw [city_dist,h,mul_one]
  · simp only [city_d]
    norm_num [matrix]

/-- The total costs of `A`, `B`, `C` in `ℓ_1`. -/
theorem city_totals : T cityScene 0 = 2 ∧ T cityScene 1 = 6 ∧ T cityScene 2 = 4 := by
  simp only [T,city_d]
  norm_num [matrix]

theorem city_ratio :
    0 < cityScene.cost 0 ∧ (voters Label).E cityScene.cost = 2 * cityScene.cost 0 := by
  obtain ⟨h0,h1,h2⟩ := city_totals
  rw [total_eq] at h0 h1 h2
  rw [uniform_E]
  constructor <;> linarith

/-- The number `h_j` of Appendix E.2 for voter `i` and the graph of Figure 1(a), whose
candidates are at distance one from each other. -/
def height (i j : Label) : ℝ := (matrix i (j+1) + matrix i (j+2) - 1) / 2

/-- Appendix E.2 applied to the graph gives the points of Section 2.2 divided by two. The
smallest `h_l` is zero for every voter, so the voter is placed at `(h_1,h_2,h_3)`. -/
theorem city_construction :
    (∀ a b, a ≠ b → dist (scene.z a) (scene.z b) = 1) ∧ gap 1 1 1 = 1/2 ∧
      (∀ i, (∀ j, 0 ≤ height i j) ∧ ∃ l, height i l = 0) ∧
      ∀ i j, 2 * height i j = (cityScene.v i).ofLp j := by
  have h (i j : Label) : height i j = ![![1/2,0,0],![0,0,0],![1/2,0,1/2]] i j := by
    have h1 (j : Label) : j+1 = ![1,2,0] j ∧ j+2 = ![2,0,1] j := by revert j; decide
    unfold height
    rw [(h1 j).1,(h1 j).2]
    revert i j
    simp only [Fin.forall_fin_succ]
    norm_num [matrix]
  refine ⟨?_,by norm_num [gap],?_,?_⟩
  · intro a b hab
    have hs : ∀ a b : Label, a ≠ b → Node.steps (candidateAt a) (candidateAt b) = 2 := by decide
    change ((Node.steps (candidateAt a) (candidateAt b) : ℕ) : ℝ) / 2 = 1
    rw [hs a b hab]
    norm_num
  · intro i
    refine ⟨fun j => ?_,1,?_⟩ <;> rw [h]
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num
  · intro i j
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [cityScene,cityAt,voterAt,pt]

end Condorcet

/-- Section 2.2 at `p = 1`. The given points of `ℓ_1^3` realize the graph with all distances
doubled, the uniform lottery costs twice as much as `A` there, and two is the optimal
distortion of the Condorcet cycle in `ℓ_1`. -/
theorem cycle_city :
    (∀ x y, dist (cityAt x) (cityAt y) = 2 * dist x y) ∧ 0 < cityScene.cost 0 ∧
      (voters Label).E cityScene.cost = 2 * cityScene.cost 0 ∧
      IsLeast {D | ∃ P, InLp 1 D profile P} 2 := by
  obtain ⟨h0,he⟩ := city_ratio
  refine ⟨city_dist,h0,he,⟨_,cycle_metric.inLp 1⟩,?_⟩
  rintro D ⟨P,h⟩
  exact le_of_mul_le_mul_right (he.symm.trans_le (uniform_lp h 3 cityScene 0)) h0

end Voting
