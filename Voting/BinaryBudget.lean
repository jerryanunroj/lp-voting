import Voting.TopTwo

/-! Section 2.3. Equation (budget). The same disjoint groups can be charged separately.
A binary profile has an exact test at each of its two midpoints. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting
variable {V C X : Type} [Fintype V] [Nonempty V] {p : Profile V C} {a b : C}

variable [Fintype C] {D : ℝ} {P : Lot C}
/-- Equation (budget) is sufficient with any number of candidates. -/
theorem disjoint_budget [MetricSpace X] (x : Scene p X) (hD : 1 ≤ D)
    (G : C → V → Prop) (hg : ∀ b i, G b i → p.pref i b a)
    (hd : ∀ i b c, G b i → G c i → b = c)
    (hb : ∀ b, 2*(1-(voters V).law (G b))*P.w b ≤ (D-1)*(voters V).law (G b)) :
    P.E x.cost ≤ D*x.cost a := by
  let f (i : V) (b : C) := bit (G b i)*dist (x.v i) (x.z a)
  have h0 := sub_nonneg.mpr hD
  have he (b) : P.w b * (x.cost b-x.cost a) ≤ (D-1)*(voters V).E (fun i => f i b) := by
    obtain ⟨h1,h2⟩ := x.support (hg b)
    unfold f
    linarith only [mul_le_mul_of_nonneg_left h2 (P.nn b),mul_le_mul_of_nonneg_right (hb b)
      (dist_nonneg (x := x.z a) (y := x.z b)),mul_le_mul_of_nonneg_left h1 h0]
  have h1 (i) : ∑ b, f i b ≤ dist (x.v i) (x.z a) := by
    by_cases hi : ∃ b, G b i
    · obtain ⟨b,hb⟩ := hi
      rw [sum_eq_single b]
      · simp [f,hb]
      · exact fun c _ hc => by simp [f,show ¬G c i from fun h => hc (hd i c b h hb)]
      · simp
    · push Not at hi
      simp [f,hi]
  have h2 := (voters V).mono h1
  have h3 := sum_le_sum (s := univ) (fun b _ => he b)
  rw [← mul_sum,← Lot.sum (f := f)] at h3
  change P.E (fun b => x.cost b-x.cost a) ≤ _ at h3
  rw [Lot.sub,Lot.const] at h3
  change _ ≤ x.cost a at h2
  linarith [mul_le_mul_of_nonneg_left h2 h0]

namespace Two
theorem pair_E (P : Lot C) (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b) (f : C → ℝ) :
    P.E f = P.w a * f a + P.w b * f b := by
  have h : (univ : Finset C) = {a,b} := by ext i; simp [hall i]
  rw [Lot.E,h,sum_insert (by simp [hab]),sum_singleton]

theorem pair_sum (P : Lot C) (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b) :
    P.w a + P.w b = 1 := by
  simpa using (pair_E P hab hall fun _ => 1).symm

def Test (D p r : ℝ) := 2*(1-p)*r ≤ (D-1)*p

theorem midpoint (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b)
    (h : ∀ x : Scene p ℝ, P.E x.cost ≤ D*x.cost a) : Test D (p.share b a) (P.w b) := by
  let t i := bit (p.pref i b a)
  let z (c : C) := if c = a then (0:ℝ) else 2
  have ha (i) : dist (t i) (z a) = t i := by simp [t,z,abs_of_nonneg (bit_nn _)]
  have hb (i) : dist (t i) (z b) = 2-t i := by
    simp only [Real.dist_eq,z,ite_eq_right hab.symm]
    rw [abs_of_nonpos (by unfold t; linarith [bit_le (p.pref i b a)])]
    ring
  have hc (i c d) (hcd : p.pref i c d) : dist (t i) (z c) ≤ dist (t i) (z d) := by
    have hle := bit_le (p.pref i b a)
    rcases hall c with rfl|rfl <;> rcases hall d with rfl|rfl
    · exact le_rfl
    · rw [ha,hb]; unfold t; linarith
    · rw [hb,ha]; unfold t; rw [bit_of hcd]; norm_num
    · exact le_rfl
  let x : Scene p ℝ := ⟨t,z,hc⟩
  have h1 : x.cost a = p.share b a := (voters V).congr ha
  have h2 : x.cost b = 2-p.share b a := by
    change (voters V).E (fun i => dist (t i) (z b)) = _
    simp only [hb,Lot.sub,Lot.const]
    rfl
  have hh := h x
  rw [pair_E P hab hall,h1,h2] at hh
  unfold Test
  linarith [congrArg (fun u : ℝ => u*p.share b a) (pair_sum P hab hall)]

theorem sufficient [MetricSpace X] (x : Scene p X) (hab : a ≠ b)
    (hall : ∀ c, c = a ∨ c = b) (hd : 1 ≤ D)
    (ht : Test D (p.share b a) (P.w b)) : P.E x.cost ≤ D*x.cost a := by
  have hu : x.cost b-x.cost a ≤ (1-p.share b a)*dist (x.z a) (x.z b) :=
    (x.support (A := fun i => p.pref i b a) fun _ h => h).2
  rw [pair_E P hab hall]
  unfold Test at ht
  linarith [mul_le_mul_of_nonneg_left hu (P.nn b),
    mul_le_mul_of_nonneg_right ht (dist_nonneg (x := x.z a) (y := x.z b)),
    mul_le_mul_of_nonneg_left (x.close a b) (sub_nonneg.mpr hd),
    congrArg (fun u : ℝ => u*x.cost a) (pair_sum P hab hall)]

/-- With two candidates equation (budget) is also necessary. -/
theorem binary_iff (hab : a ≠ b) (hall : ∀ c, c = a ∨ c = b) (hd : 1 ≤ D) :
    General D p P ↔ Test D (p.share b a) (P.w b) ∧ Test D (p.share a b) (P.w a) := by
  have flip (c) := (hall c).symm
  refine ⟨fun h => ⟨midpoint hab hall (fun x => h ℝ x a),
    midpoint hab.symm flip (fun x => h ℝ x b)⟩,?_⟩
  rintro ⟨hb,ha⟩ X _ x c
  rcases hall c with rfl|rfl
  · exact sufficient x hab hall hd hb
  · exact sufficient x hab.symm flip hd ha

end Two
end Voting
