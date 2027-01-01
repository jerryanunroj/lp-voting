import Voting.PriceGaps

/-! Section 7.1. For comparator a, let b be the farther rival and c the nearer.
The distances y = d(a,c) and u = d(a,b)-d(a,c) index the two
nonnegative contributions to each row of the six-inequality test. -/
noncomputable section
open Finset
namespace Voting.Tri
variable {V C X : Type} [MetricSpace X] {p : Profile V C}
  (x : Scene p X) (a b c : C)

/-- Equation (gaps), written as nonnegative remainders. -/
theorem gaps [Fintype C] (d : Three a b c) (hy : 0 ≤ U x a b c) (i : V) :
    0 ≤ e₀ x a b c i ∧ 0 ≤ e₁ x a b c i ∧ 0 ≤ e₂ x a c i := by
  obtain ⟨hr,hb,hc⟩ := price_gaps x d hy i
  obtain ⟨h0,h⟩ := Price.chains a x i
  rw [hr,hb,hc]
  exact ⟨sub_nonneg.mpr h0,sub_nonneg.mpr (sub_le_iff_le_add'.mpr (h b)),
    sub_nonneg.mpr (sub_le_iff_le_add'.mpr (h c))⟩

variable [Fintype V] [Nonempty V]

def R := 2 * (Fintype.card V : ℝ) * x.cost a
def E₀ := ∑ i, e₀ x a b c i
def E₁ := ∑ i, e₁ x a b c i
def E₂ := ∑ i, e₂ x a c i

omit [Nonempty V] in
theorem floors [Fintype C] (d : Three a b c) (hy : 0 ≤ U x a b c) (i : V) :
    e₀ x a b c i ≤ E₀ x a b c ∧ e₁ x a b c i ≤ E₁ x a b c ∧ e₂ x a c i ≤ E₂ x a c :=
  ⟨single_le_sum (fun j _ => (gaps x a b c d hy j).1) (mem_univ i),
   single_le_sum (fun j _ => (gaps x a b c d hy j).2.1) (mem_univ i),
   single_le_sum (fun j _ => (gaps x a b c d hy j).2.2) (mem_univ i)⟩

theorem R_eq (d : Three a b c) : R x a = E₀ x a b c +
    miss p a * Y x a c + live p b * U x a b c := by
  simp only [R,E₀,e₀,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,k_votes p a b c d,
    j_votes p a b c d,← cost_sum x]
  ring

theorem B_eq (d : Three a b c) :
    (Fintype.card V : ℝ) * (x.cost b-x.cost a) =
      wins p a b * Y x a c + lasts p b * U x a b c - E₁ x a b c := by
  simp only [E₁,e₁,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,ab_votes p a b c d,
    l_votes p a b c d,← cost_sum x]
  ring

theorem C_eq (d : Three a b c) :
    (Fintype.card V : ℝ) * (x.cost c-x.cost a) = wins p a c * Y x a c - E₂ x a c := by
  simp only [E₂,e₂,sum_sub_distrib,← Finset.mul_sum,ac_votes p a b c d,← cost_sum x]
  ring

end Voting.Tri
