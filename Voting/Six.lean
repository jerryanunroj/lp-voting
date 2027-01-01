import Voting.TriCosts
import Voting.Ballots
import Voting.SmallWitness

/-! Section 7.1. The six inequalities for three candidates. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Fintype C]
/-- The first-place margin, equation (margins). -/
def A (p : Profile V C) (D : ℝ) (f : C → ℝ) (a : C) :=
  (D-1)*miss p a - 2*∑ b, f b * wins p a b
/-- The last-place margin, equation (margins). -/
def B (p : Profile V C) (D : ℝ) (f : C → ℝ) (a : C) :=
  (D-1)*live p a - 2*lasts p a*f a
def Passes (p : Profile V C) (D : ℝ) (f : C → ℝ) :=
  ∀ i, 0 ≤ A p D f i ∧ 0 ≤ B p D f i

variable [Nonempty V] {p : Profile V C} {P : Lot C} {D : ℝ} {a b c : C}

theorem A_test (h : General D p P) (a : C) : 0 ≤ A p D P.w a := by
  rw [← show 1+2*((D-1)/2) = D by ring] at h
  have hh := Cert.binary_sum h a
  have he : ∑ i, bit (noFirst p i a) = miss p a := cnt_compl (first p a)
  rw [he] at hh
  change ∑ b, P.w b * wins p a b ≤ _ at hh
  unfold A
  linarith

theorem B_test (h : General D p P) (hab : a ≠ b) : 0 ≤ B p D P.w a := by
  rw [← show 1+2*((D-1)/2) = D by ring] at h
  let t (i : C) := bit (i = a)
  let r i := bit (¬last p a i)
  let g i (j : C) := bit (j = a ∧ last p a i)
  have hs (i j) : g i j ≤ t j ∧ t j ≤ r i + g i j := by
    by_cases he : j = a <;> by_cases hl : last p a i <;> norm_num [g,r,t,he,hl,bit]
  have ho (i j k) (he : p.pref i j k) : g i j ≤ g i k := by
    by_cases hh : j = a ∧ last p a i
    · have hc : k = j := p.anti (by rw [hh.1]; exact hh.2 k) he
      rw [hc]
    · unfold g
      rw [bit_not hh]
      exact bit_nn _
  have hh := (h.against b).biased t r g (bit_not hab.symm)
    (fun _ => bit_nn _) (fun _ _ => bit_nn _) hs ho
  have he (i) : P.E (g i) = P.w a * bit (last p a i) := by
    by_cases hl : last p a i <;> simp [Lot.E,g,bit,hl]
  have hf : ∑ i, r i = live p a := cnt_compl (last p a)
  have h1 := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  rw [mul_left_comm _ ((D-1)/2),voters_sum,voters_sum,hf] at h1
  simp only [he,← mul_sum] at h1
  unfold B lasts cnt
  linarith

omit [Fintype V] [Nonempty V] in
theorem farther {X : Type} [MetricSpace X] (hc : Fintype.card C = 3) (x : Scene p X) (a : C) :
    ∃ b c, Three a b c ∧ 0 ≤ U x a b c := by
  obtain ⟨b,c,d⟩ := rivals hc a
  rcases le_total (dist (x.z a) (x.z c)) (dist (x.z a) (x.z b)) with h|h
  · exact ⟨b,c,d,sub_nonneg.mpr h⟩
  · exact ⟨c,b,d.swap,sub_nonneg.mpr h⟩

def slack {X : Type} [MetricSpace X] (x : Scene p X) (a : C) (D : ℝ) (P : Lot C) :=
  2*n p*(D*x.cost a - P.E x.cost)

theorem slack_eq {X : Type} [MetricSpace X] (x : Scene p X) (d : Three a b c)
    (D : ℝ) (P : Lot C) :
    slack x a D P =
      (D-1)*E₀ x a b c + 2*P.w b*E₁ x a b c + 2*P.w c*E₂ x a c +
      A p D P.w a*Y x a c + B p D P.w b*U x a b c := by
  have hp := P.total
  rw [d.sum] at hp
  have h0 := R_eq x a b c d
  unfold R at h0
  unfold slack A B Lot.E n
  rw [d.sum,d.sum,wins_self]
  linear_combination (D-1)*h0 - 2*P.w b*B_eq x a b c d - 2*P.w c*C_eq x a b c d -
    2*(Fintype.card V : ℝ)*x.cost a*hp

omit [Nonempty V] in
theorem errors_nn {X : Type} [MetricSpace X] (x : Scene p X) (d : Three a b c) (h : 0 ≤ U x a b c) :
    0 ≤ E₀ x a b c ∧ 0 ≤ E₁ x a b c ∧ 0 ≤ E₂ x a c :=
  ⟨sum_nonneg fun i _ => (gaps x a b c d h i).1,sum_nonneg fun i _ => (gaps x a b c d h i).2.1,
   sum_nonneg fun i _ => (gaps x a b c d h i).2.2⟩

/-- The lemma on six inequalities. -/
theorem six (hc : Fintype.card C = 3) (hD : 1 ≤ D) :
    General D p P ↔ Passes p D P.w := by
  constructor
  · intro h a
    obtain ⟨_,_,d⟩ := rivals hc a
    exact ⟨A_test h a,B_test h d.ab⟩
  intro h X _ x a
  obtain ⟨b,c,d,hu⟩ := farther hc x a
  have hs : 0 ≤ slack x a D P := by
    rw [slack_eq x d]
    obtain ⟨h0,h1,h2⟩ := errors_nn x d hu
    have hb := P.nn b
    have hc' := P.nn c
    have ha := (h a).1
    have hB := (h b).2
    have hy : 0 ≤ Y x a c := dist_nonneg
    have hd := sub_nonneg.mpr hD
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs (mul_pos two_pos (npos p)))

end Voting.Tri
