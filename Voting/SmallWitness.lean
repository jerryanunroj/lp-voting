import Voting.SizeTools
import Voting.BinaryScene

/-! Appendix F.1. Small exact lower-bound certificates. The supplied rankings and natural
multipliers can be checked by reduction, using only the binary inequalities. -/
noncomputable section
namespace Voting.Cert
open Finset
variable {n m : ℕ}

def den (r : Fin n → Fin m → ℕ) (w : Fin m → ℕ) :=
  ∑ a, w a * ∑ v, if ∀ b, r v a ≤ r v b then (0:ℕ) else 1

def col (r : Fin n → Fin m → ℕ) (w : Fin m → ℕ) (b : Fin m) :=
  ∑ a, w a * ∑ v, if r v a < r v b then (1:ℕ) else 0

/-- Equation (binary) for the vote counts. -/
theorem binary_sum {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C}
    {L : ℝ} {P : Lot C} (h : General (1+2*L) p P) (a : C) :
    P.E (fun b => ∑ v, bit (won p v a b)) ≤ L * ∑ v, bit (noFirst p v a) := by
  have he := mul_le_mul_of_nonneg_left (h.binary a) (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  rw [mul_left_comm _ L,← Lot.mul] at he
  simp_rw [voters_sum] at he
  exact he

theorem check [Nonempty (Fin n)] [Nonempty (Fin m)] {D : ℝ} (hd : NM.Met n m D)
    (r : Fin n → Fin m → ℕ) (w : Fin m → ℕ) (K W : ℕ)
    (hi : ∀ v a b, r v a = r v b → a = b)
    (hk : den r w = K) (hw : ∀ b, col r w b = W) :
    (W:ℝ) ≤ ((D-1)/2) * K := by
  let p : Profile (Fin n) (Fin m) := ⟨r,fun v _ _ => hi v _ _⟩
  obtain ⟨P,hP⟩ := hd _ _ p (Fintype.card_fin _) (Fintype.card_fin _)
  rw [← show 1+2*((D-1)/2)=D by ring] at hP
  have hn (a v) : (if ∀ b, r v a ≤ r v b then (0:ℝ) else 1) = bit (noFirst p v a) := by
    by_cases h : ∀ b, r v a ≤ r v b <;> simp [bit,noFirst,Profile.pref,p,h]
  have ht (a v b) : (if r v a < r v b then (1:ℝ) else 0) = bit (won p v a b) := by
    simp [bit,won,Profile.pref,p]
  have hd' : ∑ a, (w a:ℝ) * ∑ v, bit (noFirst p v a) = K := by
    rw [← hk]
    simp only [den,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,hn]
  have hw' (b) : ∑ a, (w a:ℝ) * ∑ v, bit (won p v a b) = W := by
    rw [← hw b]
    simp only [col,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ht]
  have he := P.congr hw'
  rw [Lot.const,Lot.sum] at he
  simp only [Lot.mul] at he
  rw [← he,← hd',Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm _ (w a:ℝ)]
  exact mul_le_mul_of_nonneg_left (binary_sum hP a) (by positivity)

/-- Each vector lists the ranks of A, B, C, D, starting at zero.
These are the three rows of the table and the doubled first row. -/
theorem lb34 {D : ℝ} (hd : NM.Met 3 4 D) : 2+1/45 ≤ D := by
  have h := check hd
    ![ ![0,1,2,3], ![3,2,0,1], ![2,1,3,0]] ![6,3,7,5]
    45 23 (by decide) (by decide) (by decide)
  norm_num at h
  linarith

theorem lb44 {D : ℝ} (hd : NM.Met 4 4 D) : 2+1/51 ≤ D := by
  have h := check hd
    ![ ![0,1,2,3], ![3,1,0,2], ![0,2,3,1], ![3,1,2,0]] ![5,2,6,5]
    51 26 (by decide) (by decide) (by decide)
  norm_num at h
  linarith

theorem lb54 {D : ℝ} (hd : NM.Met 5 4 D) : 2+4/135 ≤ D := by
  have h := check hd
    ![ ![0,1,2,3], ![2,0,1,3], ![0,3,1,2], ![3,1,2,0], ![3,2,1,0]] ![21,17,14,23]
    270 139 (by decide) (by decide) (by decide)
  norm_num at h
  linarith

theorem lb64 {D : ℝ} (hd : NM.Met 6 4 D) : 2+1/45 ≤ D := by
  have h := check hd
    ![ ![0,1,2,3], ![3,2,0,1], ![2,1,3,0], ![0,1,2,3], ![3,2,0,1], ![2,1,3,0]] ![6,3,7,5]
    90 46 (by decide) (by decide) (by decide)
  norm_num at h
  linarith

/-- Three to six voters and at least four candidates. -/
theorem four_small (hn : 3 ≤ n) (hu : n ≤ 6) (hm : 4 ≤ m) :
    2+1/51 ≤ DMetNM n m := by
  apply NM.le_dm
  intro D hD
  have hd := NM.sub hm hD
  have hs : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · linarith only [lb34 hd]
  · linarith only [lb44 hd]
  · linarith only [lb54 hd]
  · linarith only [lb64 hd]

end Voting.Cert
