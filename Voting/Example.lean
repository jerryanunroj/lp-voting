import Voting.BinaryScene
import Voting.Exact
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum

/-! Section 3.2. A three-ranking lower bound. We vary the multiplicities to give a
single certificate valid for every electorate size at least seven. -/
noncomputable section
namespace Voting
namespace Example
inductive Label
| A | B | C
deriving Fintype, DecidableEq
open Label
instance : Nonempty Label := ⟨A⟩
theorem size : Fintype.card Label = 3 := by decide

variable (x y z : ℕ)
abbrev Person := Fin x ⊕ Fin y ⊕ Fin z

def row : Person x y z → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def rank : Fin 3 → Label → ℕ
  | 0, A => 0
  | 0, C => 1
  | 0, B => 2
  | 1, B => 0
  | 1, C => 1
  | 1, A => 2
  | 2, C => 0
  | 2, B => 1
  | 2, A => 2

theorem rank_inj (r : Fin 3) : Function.Injective (rank r) := by
  intro a b
  fin_cases r <;> cases a <;> cases b <;> simp [rank]

def election : Profile (Person x y z) Label where
  rank i := rank (row x y z i)
  inj _ := rank_inj _

theorem top (r : Fin 3) : ∃ a, rank r a = 0 := by
  fin_cases r
  · exact ⟨A,rfl⟩
  · exact ⟨B,rfl⟩
  · exact ⟨C,rfl⟩

theorem not_first (i : Person x y z) (a : Label) :
    noFirst (election x y z) i a ↔ 0 < rank (row x y z i) a := by
  unfold noFirst Profile.pref
  obtain ⟨b,hb⟩ := top (row x y z i)
  change (¬∀ j, rank (row x y z i) a ≤ rank (row x y z i) j) ↔ _
  exact ⟨fun h => Nat.pos_of_ne_zero (fun e => h (fun j => by rw [e]; omega)),
    fun h g => by have hx := g b; omega⟩

theorem card : Fintype.card (Person x y z) = x + y + z := by simp [Person,add_assoc]

variable [Nonempty (Person x y z)]
def rowTotal (F : Fin 3 → ℝ) := x * F 0 + y * F 1 + z * F 2

theorem total (F : Fin 3 → ℝ) :
    ((x:ℝ)+y+z) * (voters (Person x y z)).E (fun i => F (row x y z i)) = rowTotal x y z F := by
  have h : ((x:ℝ)+y+z) ≠ 0 := by
    have hh : 0 < x + y + z := (card x y z) ▸ Fintype.card_pos (α := Person x y z)
    exact_mod_cast hh.ne'
  unfold Lot.E
  simp only [voters,card,Nat.cast_add,Fintype.sum_sum_type,row,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,rowTotal]
  field_simp
  ring

def M (a : Label) := ((x:ℝ)+y+z) * (voters (Person x y z)).E
  (fun v => bit (noFirst (election x y z) v a))
def G (a b : Label) := ((x:ℝ)+y+z) * (voters (Person x y z)).E
  (fun v => bit (won (election x y z) v a b))

theorem M_calc (a : Label) :
    M x y z a = rowTotal x y z (fun r => bit (0 < rank r a)) := by
  simp only [M,not_first]
  exact total x y z (fun r => bit (0 < rank r a))
theorem G_calc (a b : Label) :
    G x y z a b = rowTotal x y z (fun r => bit (rank r a < rank r b)) := by
  simp only [G,won,Profile.pref,not_le]
  exact total x y z (fun r => bit (rank r a < rank r b))

def denom : Label → ℝ
  | A => (y:ℝ)+z
  | B => (x:ℝ)+z
  | C => (x:ℝ)+y
def entry : Label → Label → ℝ
  | A, A => 0
  | A, _ => x
  | B, A => (y:ℝ)+z
  | B, B => 0
  | B, C => y
  | C, A => (y:ℝ)+z
  | C, B => (x:ℝ)+z
  | C, C => 0

theorem M_eq (a : Label) : M x y z a = denom x y z a := by
  rw [M_calc]
  cases a <;> norm_num [rowTotal,denom,rank,bit]
theorem G_eq (a b : Label) : G x y z a b = entry x y z a b := by
  rw [G_calc]
  cases a <;> cases b <;> norm_num [rowTotal,entry,rank,bit]

theorem bounds {P : Lot Label} {L : ℝ} (h : General (1+2*L) (election x y z) P) (a : Label) :
    P.E (entry x y z a) ≤ L * denom x y z a := by
  have he : entry x y z a = G x y z a := funext fun b => (G_eq x y z a b).symm
  rw [he,← M_eq]
  unfold G M
  rw [Lot.mul,mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (h.binary a) (by positivity)

/-- Section 3.2. The weights are in the order A, B, C. -/
theorem seven_test {P : Lot Label} {L : ℝ} (h : General (1+2*L) (election 3 3 1) P) :
    84 ≤ 166*L := by
  have cols (i : Label) :
      16*entry 3 3 1 A i + 12*entry 3 3 1 B i + 9*entry 3 3 1 C i = 84 := by
    cases i <;> norm_num [entry]
  have total := P.congr cols
  simp only [Lot.add,Lot.mul,Lot.const] at total
  have ha := bounds 3 3 1 h A
  have hb := bounds 3 3 1 h B
  have hc := bounds 3 3 1 h C
  norm_num [denom] at ha hb hc
  linarith

end Example

/-- The seven ballots suffice for every family of sizes that contains them. -/
theorem Scope.seven (S : Scope) (hs : S.ok 7 3) : 2+1/83 ≤ S.dm := by
  apply le_csInf S.feasible
  intro D h
  have hi : S.good (Example.Person 3 3 1) Example.Label := by
    unfold good
    rw [Example.card,Example.size]
    exact hs
  obtain ⟨P,hP⟩ := (show S.met D from h) _ _ (Example.election 3 3 1) hi
  rw [← show 1+2*((D-1)/2)=D by ring] at hP
  linarith [Example.seven_test hP]

/-- Section 3.2. Seven voters and at least three candidates. -/
theorem seven_nm {m : ℕ} (hm : 3 ≤ m) : 2+1/83 ≤ DMetNM 7 m := by
  rw [DMetNM,Exact.dm_eq]
  exact Scope.seven _ ⟨rfl,hm⟩
theorem seven_m {m : ℕ} (hm : 3 ≤ m) : 2+1/83 ≤ DMetM m := by
  rw [DMetM,Exact.dm_eq]
  exact Scope.seven _ ⟨trivial,hm⟩
theorem seven_all : 2+1/83 ≤ DMet := by simpa using Scope.full.seven trivial

end Voting
