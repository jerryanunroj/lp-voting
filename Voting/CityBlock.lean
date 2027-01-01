import Voting.Model

/-! Appendix E.2 and Section 6. With three candidates, all distances between voters
and candidates in any metric space can be realized in `ℓ_1^3`. -/
noncomputable section
namespace Voting
namespace CityBlock

/-- The position of candidate `i` on the `i`-th axis. -/
def gap (d₁ d₂ d₃ : ℝ) : ℝ := (d₁ + d₂ - d₃) / 2

/-- A point of `ℓ_1^3` with given distances to three candidates on the axes. The numbers
`x`, `y`, `z` are the distances of the voter and `a`, `b`, `c` the distances between the
candidates `2,3`, `1,3` and `1,2`. -/
theorem voter {a b c x y z : ℝ} (h1 : a ≤ y + z) (h2 : b ≤ x + z) (h3 : c ≤ x + y)
    (k1 : x ≤ y + c) (k2 : y ≤ x + c) (k3 : x ≤ z + b) (k4 : z ≤ x + b)
    (k5 : y ≤ z + a) (k6 : z ≤ y + a) (t1 : a ≤ b + c) (t2 : b ≤ a + c) (t3 : c ≤ a + b) :
    ∃ u v w : ℝ, |u - gap b c a| + |v| + |w| = x ∧ |u| + |v - gap a c b| + |w| = y ∧
      |u| + |v| + |w - gap a b c| = z := by
  unfold gap
  have key (u v w : ℝ) (hu : u ≤ 0) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (hu' : u ≤ (b+c-a)/2) (hv' : v ≤ (a+c-b)/2) (hw' : w ≤ (a+b-c)/2) :
      |u - (b+c-a)/2| + |v| + |w| = (b+c-a)/2 - u + v + w ∧
      |u| + |v - (a+c-b)/2| + |w| = -u + ((a+c-b)/2 - v) + w ∧
      |u| + |v| + |w - (a+b-c)/2| = -u + v + ((a+b-c)/2 - w) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu'),abs_of_nonpos (sub_nonpos.mpr hv'),
      abs_of_nonpos (sub_nonpos.mpr hw'),abs_of_nonpos hu,abs_of_nonneg hv,abs_of_nonneg hw]
    refine ⟨?_,?_,?_⟩ <;> ring
  have key2 (u v w : ℝ) (hu : 0 ≤ u) (hv : v ≤ 0) (hw : 0 ≤ w)
      (hu' : u ≤ (b+c-a)/2) (hv' : v ≤ (a+c-b)/2) (hw' : w ≤ (a+b-c)/2) :
      |u - (b+c-a)/2| + |v| + |w| = (b+c-a)/2 - u - v + w ∧
      |u| + |v - (a+c-b)/2| + |w| = u + ((a+c-b)/2 - v) + w ∧
      |u| + |v| + |w - (a+b-c)/2| = u - v + ((a+b-c)/2 - w) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu'),abs_of_nonpos (sub_nonpos.mpr hv'),
      abs_of_nonpos (sub_nonpos.mpr hw'),abs_of_nonneg hu,abs_of_nonpos hv,abs_of_nonneg hw]
    refine ⟨?_,?_,?_⟩ <;> ring
  have key3 (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ 0)
      (hu' : u ≤ (b+c-a)/2) (hv' : v ≤ (a+c-b)/2) (hw' : w ≤ (a+b-c)/2) :
      |u - (b+c-a)/2| + |v| + |w| = (b+c-a)/2 - u + v - w ∧
      |u| + |v - (a+c-b)/2| + |w| = u + ((a+c-b)/2 - v) - w ∧
      |u| + |v| + |w - (a+b-c)/2| = u + v + ((a+b-c)/2 - w) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu'),abs_of_nonpos (sub_nonpos.mpr hv'),
      abs_of_nonpos (sub_nonpos.mpr hw'),abs_of_nonneg hu,abs_of_nonneg hv,abs_of_nonpos hw]
    refine ⟨?_,?_,?_⟩ <;> ring
  -- The three numbers `h_i` of the paper.
  let p := (y+z-a)/2
  let q := (x+z-b)/2
  let r := (x+y-c)/2
  have hp : 0 ≤ p := by simp only [p]; linarith
  have hq : 0 ≤ q := by simp only [q]; linarith
  have hr : 0 ≤ r := by simp only [r]; linarith
  have hmin : (p ≤ q ∧ p ≤ r) ∨ (q ≤ p ∧ q ≤ r) ∨ (r ≤ p ∧ r ≤ q) := by
    rcases le_total p q with h|h
    · rcases le_total p r with h'|h'
      · exact .inl ⟨h,h'⟩
      · exact .inr (.inr ⟨h',h'.trans h⟩)
    · rcases le_total q r with h'|h'
      · exact .inr (.inl ⟨h,h'⟩)
      · exact .inr (.inr ⟨h'.trans h,h'⟩)
  rcases hmin with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
  · refine ⟨-p,q-p,r-p,?_⟩
    obtain ⟨e1,e2,e3⟩ := key (-p) (q-p) (r-p) (by linarith) (by linarith) (by linarith)
      (by simp only [p]; linarith) (by simp only [p,q]; linarith) (by simp only [p,r]; linarith)
    rw [e1,e2,e3]
    refine ⟨?_,?_,?_⟩ <;> simp only [p,q,r] <;> ring
  · refine ⟨p-q,-q,r-q,?_⟩
    obtain ⟨e1,e2,e3⟩ := key2 (p-q) (-q) (r-q) (by linarith) (by linarith) (by linarith)
      (by simp only [p,q]; linarith) (by simp only [q]; linarith) (by simp only [q,r]; linarith)
    rw [e1,e2,e3]
    refine ⟨?_,?_,?_⟩ <;> simp only [p,q,r] <;> ring
  · refine ⟨p-r,q-r,-r,?_⟩
    obtain ⟨e1,e2,e3⟩ := key3 (p-r) (q-r) (-r) (by linarith) (by linarith) (by linarith)
      (by simp only [p,r]; linarith) (by simp only [q,r]; linarith) (by simp only [r]; linarith)
    rw [e1,e2,e3]
    refine ⟨?_,?_,?_⟩ <;> simp only [p,q,r] <;> ring

/-- The point with the given coordinates. -/
def pt (u v w : ℝ) : Space 1 3 := WithLp.toLp (expo 1) ![u,v,w]

theorem dist_pt (u v w u' v' w' : ℝ) :
    dist (pt u v w) (pt u' v' w') = |u - u'| + |v - v'| + |w - w'| := by
  rw [Space.dist_eq le_rfl]
  simp [pt,Fin.sum_univ_three]

end CityBlock
open CityBlock

/-- Appendix E.2. The distances from the voters to the candidates and between the
candidates are unchanged. -/
theorem city_block {V C : Type} [Fintype C] {p : Profile V C} (hC : Fintype.card C = 3)
    {X : Type} [MetricSpace X] (x : Scene p X) :
    ∃ y : Scene p (Space 1 3), (∀ v c, dist (y.v v) (y.z c) = dist (x.v v) (x.z c)) ∧
      ∀ c c', dist (y.z c) (y.z c') = dist (x.z c) (x.z c') := by
  let f := Fintype.equivFinOfCardEq hC
  let q (i : Fin 3) := x.z (f.symm i)
  let a := dist (q 1) (q 2)
  let b := dist (q 0) (q 2)
  let c := dist (q 0) (q 1)
  have ta : a ≤ b + c := by
    simp only [a,b,c]; linarith [dist_triangle (q 1) (q 0) (q 2),dist_comm (q 1) (q 0)]
  have tb : b ≤ a + c := by simp only [a,b,c]; linarith [dist_triangle (q 0) (q 1) (q 2)]
  have tc : c ≤ a + b := by
    simp only [a,b,c]; linarith [dist_triangle (q 0) (q 2) (q 1),dist_comm (q 1) (q 2)]
  have hv (v : V) := voter (a := a) (b := b) (c := c) (x := dist (x.v v) (q 0))
    (y := dist (x.v v) (q 1)) (z := dist (x.v v) (q 2))
    (by simp only [a]; linarith [dist_triangle (q 1) (x.v v) (q 2),dist_comm (q 1) (x.v v)])
    (by simp only [b]; linarith [dist_triangle (q 0) (x.v v) (q 2),dist_comm (q 0) (x.v v)])
    (by simp only [c]; linarith [dist_triangle (q 0) (x.v v) (q 1),dist_comm (q 0) (x.v v)])
    (by simp only [c]; linarith [dist_triangle (x.v v) (q 1) (q 0),dist_comm (q 1) (q 0)])
    (by simp only [c]; linarith [dist_triangle (x.v v) (q 0) (q 1)])
    (by simp only [b]; linarith [dist_triangle (x.v v) (q 2) (q 0),dist_comm (q 2) (q 0)])
    (by simp only [b]; linarith [dist_triangle (x.v v) (q 0) (q 2)])
    (by simp only [a]; linarith [dist_triangle (x.v v) (q 2) (q 1),dist_comm (q 2) (q 1)])
    (by simp only [a]; linarith [dist_triangle (x.v v) (q 1) (q 2)]) ta tb tc
  choose s t w h0 h1 h2 using hv
  let z : Fin 3 → Space 1 3 := ![pt (gap b c a) 0 0,pt 0 (gap a c b) 0,pt 0 0 (gap a b c)]
  have hd (v : V) (i : Fin 3) : dist (pt (s v) (t v) (w v)) (z i) = dist (x.v v) (q i) := by
    fin_cases i
    · simpa [z,dist_pt] using h0 v
    · simpa [z,dist_pt] using h1 v
    · simpa [z,dist_pt] using h2 v
  have hz (i j : Fin 3) : dist (z i) (z j) = dist (q i) (q j) := by
    have ga : 0 ≤ gap b c a := by unfold gap; linarith
    have gb : 0 ≤ gap a c b := by unfold gap; linarith
    have gc : 0 ≤ gap a b c := by unfold gap; linarith
    have e1 : gap b c a + gap a c b = c := by unfold gap; ring
    have e2 : gap b c a + gap a b c = b := by unfold gap; ring
    have e3 : gap a c b + gap a b c = a := by unfold gap; ring
    fin_cases i <;> fin_cases j <;>
      simp [z,dist_pt,abs_of_nonneg ga,abs_of_nonneg gb,abs_of_nonneg gc]
    · exact e1
    · exact e2
    · rw [e1]; exact dist_comm _ _
    · exact e3
    · rw [e2]; exact dist_comm _ _
    · rw [e3]; exact dist_comm _ _
  have hf (d : C) : q (f d) = x.z d := by simp [q]
  refine ⟨⟨fun v => pt (s v) (t v) (w v),fun d => z (f d),?_⟩,?_,?_⟩
  · intro i d d' h
    rw [hd,hd,hf,hf]
    exact x.comp i d d' h
  · intro v d
    change dist (pt (s v) (t v) (w v)) (z (f d)) = _
    rw [hd,hf]
  · intro d d'
    change dist (z (f d)) (z (f d')) = _
    rw [hz,hf,hf]

end Voting
