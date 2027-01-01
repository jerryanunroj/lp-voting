import Voting.Lot
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independently choose one of a finite set of values at each coordinate.
The coordinate distributions need not be identical. -/
noncomputable section
open Finset
open scoped Classical
namespace Voting.Lot
variable {I A : Type} [Fintype I] [Fintype A] (P : I → Lot A)

def family : Lot (I → A) where
  w x := ∏ i, (P i).w (x i)
  nn x := prod_nonneg fun _ _ => (P _).nn _
  total := by
    rw [← Fintype.prod_sum (fun i a => (P i).w a)]
    simp [Lot.total]

theorem family_prod (g : I → A → ℝ) :
    (family P).E (fun x => ∏ i, g i (x i)) = ∏ i, (P i).E (g i) := by
  simp only [family,E,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (P i).w a * g i a)).symm

theorem marginal (i : I) (g : A → ℝ) :
    (family P).E (fun x => g (x i)) = (P i).E g := by
  have e (j : I) : (P j).E (fun a => if i = j then g a else 1) =
      if i = j then (P j).E g else 1 := by
    by_cases h : i = j <;> simp [h]
  have h := family_prod P (fun j a => if i = j then g a else 1)
  simp only [e,Fintype.prod_ite_eq] at h
  exact h
end Voting.Lot
