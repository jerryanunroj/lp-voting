import Voting.Lot
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Finite minimax in the particular form needed for the three labels.
The proof uses a closest point in the simplex, with a direct quadratic estimate. -/
noncomputable section
open Finset
namespace Voting

variable {I J : Type} [Fintype I] [Fintype J]

/-- The nearest feasible imbalance is zero. A short segment to the
response at the opposite prices would otherwise improve it. -/
theorem balance_zero [Nonempty I] (M : I → J → ℝ)
    (h : ∀ t : J → ℝ, ∃ i, 0 ≤ ∑ j, t j * M i j) :
    ∃ P : Lot I, ∀ j, P.E (fun i => M i j) = 0 := by
  let F (p : I → ℝ) := ∑ j, (∑ i, p i * M i j) ^ 2
  have cont : Continuous F := by unfold F; fun_prop
  let S := {p : I → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  have ne : S.Nonempty := ⟨(voters I).w,(voters I).nn,(voters I).total⟩
  have compact : IsCompact S := by
    apply (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset
    · exact (isClosed_Ici (a := (0 : I → ℝ))).inter
        (isClosed_eq (show Continuous (fun p : I → ℝ => ∑ i, p i) by fun_prop) continuous_const)
    · intro p hp
      refine ⟨hp.1,fun i => ?_⟩
      exact (single_le_sum (f := p) (fun a _ => hp.1 a) (mem_univ i)).trans_eq hp.2
  obtain ⟨p,hp,hf⟩ := compact.exists_isMinOn ne cont.continuousOn
  let P : Lot I := ⟨p,hp.1,hp.2⟩
  let x j := P.E (fun i => M i j)
  let A := ∑ j, (x j)^2
  refine ⟨P,?_⟩
  intro j
  by_contra hn
  have ha : 0 < A := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,mem_univ _,sq_pos_of_ne_zero hn⟩
  obtain ⟨i,hi⟩ := h (fun k => -x k)
  simp only [neg_mul,sum_neg_distrib,neg_nonneg] at hi
  let C := ∑ k, (M i k - x k)^2
  have hc : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  let θ := min 1 (A/(C+1))
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have hle : θ ≤ 1 := min_le_left _ _
  have hlt : θ * C < A := by
    have he := (le_div_iff₀ (show 0 < C+1 by linarith)).mp (min_le_right 1 (A/(C+1)))
    change θ*(C+1) ≤ A at he
    linarith
  let Q := P.mix (.point i) θ hθ.le hle
  have hmin : A ≤ ∑ k, (Q.E (fun l => M l k)) ^ 2 :=
    hf (show Q.w ∈ S from ⟨Q.nn,Q.total⟩)
  have he : A ≤ ∑ k, ((x k ^ 2 + (2*θ)*(x k * M i k - x k^2)) +
      θ^2 * (M i k - x k)^2) := by
    apply hmin.trans_eq
    apply sum_congr rfl
    intro k _
    simp only [Q,Lot.mix_E,Lot.point_E,x]
    ring
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum] at he
  change A ≤ A + (2*θ)*((∑ k, x k * M i k) - A) + θ^2*C at he
  linarith [mul_lt_mul_of_pos_left hlt hθ,mul_pos hθ ha,mul_nonpos_of_nonneg_of_nonpos hθ.le hi]

end Voting
