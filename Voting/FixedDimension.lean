import Voting.Boundary
import Voting.MetricSizes

/-! Section 7. Optima in `ℓ_s^d` for a fixed dimension `d ≥ 1`, for all realizations and
for strict realizations with distinct locations. -/
noncomputable section
namespace Voting

/-- The optimum for `n` voters and `m` candidates over all realizations in `ℓ_s^d`. -/
def bySize (s : ℝ) (d n m : ℕ) := Fixed.weakValue (Space s d) (fun i => i=n) m
/-- The same for distinct locations and strict distance comparisons. -/
def strictSize (s : ℝ) (d n m : ℕ) := Fixed.value (Space s d) (fun i => i=n) m

variable {s : ℝ} {d n m : ℕ}

theorem strictSize_le_bySize (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) :
    strictSize s d n m ≤ bySize s d n m := by
  have := space_nontrivial s hd
  exact Fixed.value_le_weak (T := fun i => i=n) hn hm rfl

theorem bySize_le (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) : bySize s d n m ≤ DLpNM s n m := by
  have := space_nontrivial s hd
  exact NM.le_dl fun _ h => Fixed.weakValue_le (T := fun i => i=n) hn hm rfl
    (Fixed.weak_from_lp d h)

/-- The lower bound `L_n` in every positive dimension, for distinct locations and strict
comparisons. -/
theorem binary_le_strictSize (hd : 1 ≤ d) (hn : 0 < n) (hm : 2 ≤ m) :
    binary n ≤ strictSize s d n m := by
  have := space_nontrivial s hd
  exact Fixed.lower (T := fun i => i=n) hn hm rfl

theorem one_le_strictSize (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) :
    1 ≤ strictSize s d n m := by
  have := space_nontrivial s hd
  exact Fixed.le_value fun _ h => Fixed.one (T := fun i => i=n) hn hm h rfl

/-- The chain of inequalities between the optima at given sizes. -/
theorem size_chain (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) :
    strictSize s d n m ≤ bySize s d n m ∧ bySize s d n m ≤ DLpNM s n m ∧
      DLpNM s n m ≤ DMetNM n m :=
  ⟨strictSize_le_bySize hd hn hm,bySize_le hd hn hm,NM.comparison s hn hm⟩

/-- Outside the classification all the optima agree, in every positive dimension. -/
theorem boundary_dimension (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) (h : ¬Separates n m) :
    strictSize s d n m = DMetNM n m ∧ bySize s d n m = DMetNM n m := by
  obtain ⟨h1,h2,h3⟩ := size_chain (s := s) hd hn hm
  have h4 : DMetNM n m ≤ strictSize s d n m := by
    by_cases hc : m = 1
    · subst m
      rw [(NM.one_label s hn).2]
      exact one_le_strictSize hd hn hm
    · rw [boundary_metric hn (by omega) h]
      exact binary_le_strictSize hd hn (by omega)
  exact ⟨le_antisymm (h1.trans (h2.trans h3)) h4,le_antisymm (h2.trans h3) (h4.trans h1)⟩

end Voting
