import Voting.SmallSizes
import Voting.Compromise

/-! Section 7.4. The metric optimum exceeds `L_n` exactly for the sizes in the
classification, and then by at least `1/416`. In the remaining cases it equals `L_n`. -/
noncomputable section
namespace Voting

/-- The sizes in the classification of election sizes. -/
def Separates (n m : ℕ) := 3 ≤ n ∧ 3 ≤ m ∧ (n,m) ∉ ({(4,3),(6,3)} : Set (ℕ × ℕ))
variable {n m : ℕ}

theorem separates_iff : Separates n m ↔ 3 ≤ n ∧ 3 ≤ m ∧ (4 ≤ m ∨ (n ≠ 4 ∧ n ≠ 6)) := by
  simp [Separates]
  omega

/-- Section 7.3. Use the compromise family at each size, then copy candidates. -/
theorem compromise_metric (hn : 7 ≤ n) (hm : 3 ≤ m) : 2+1/416 ≤ DMetNM n m := by
  apply NM.le_dm
  intro D hD
  obtain ⟨a,b,d,_,he,_,_,_,_,_,hne,h⟩ := Example.family n hn
  obtain ⟨P,hP⟩ := NM.sub hm hD _ _ (Example.election (b+d) b a)
    (by rw [Example.card]; omega) Example.size
  exact h D P hP

/-- A common metric lower bound for all sizes in the classification except three
candidates with three or five voters. -/
theorem metric_above_two (h : Separates n m) (h3 : m = 3 → 7 ≤ n) :
    2+1/416 ≤ DMetNM n m := by
  by_cases hv : 7 ≤ n
  · exact compromise_metric hv h.2.1
  · have hm := h.2.1
    linarith [Cert.four_small (n := n) (m := m) h.1 (by omega) (by omega)]

theorem metric_margin (h : Separates n m) : binary n + 1/416 ≤ DMetNM n m := by
  by_cases h3 : m = 3 → 7 ≤ n
  · linarith [metric_above_two h h3,binary_two n]
  obtain ⟨rfl,hn⟩ := Classical.not_imp.mp h3
  have h' := separates_iff.mp h
  rw [Tri.small_value h.1 (by omega)]
  rcases (show n = 3 ∨ n = 5 by omega) with rfl|rfl <;> norm_num [binary]

/-- For at least two candidates the metric optimum is `L_n` in all other cases. -/
theorem boundary_metric (hn : 0 < n) (hm : 2 ≤ m) (h : ¬Separates n m) :
    DMetNM n m = binary n := by
  by_cases h2 : m = 2
  · subst m; exact (NM.two_labels 2 hn).2
  by_cases h1 : n = 1
  · subst n; rw [(NM.one_voter 2 (show 0 < m by omega)).2]; norm_num [binary]
  by_cases h3 : n = 2
  · subst n; simpa [binary] using (NM.two_voters 2 hm).2
  rw [separates_iff] at h
  rw [show m = 3 by omega,Tri.small_value (by omega) (by omega)]
  rcases (show n = 4 ∨ n = 6 by omega) with rfl|rfl <;> norm_num [binary]

theorem strict_iff_above (hn : 0 < n) (hm : 2 ≤ m) :
    Separates n m ↔ binary n < DMetNM n m := by
  refine ⟨fun h => by linarith [metric_margin h],fun h => ?_⟩
  by_contra hn'
  exact h.ne (boundary_metric hn hm hn').symm

/-- In all other cases the optimum in every `ℓ_s` equals the metric optimum. -/
theorem boundary_lp (s : ℝ) (hn : 0 < n) (hm : 0 < m) (h : ¬Separates n m) :
    DLpNM s n m = DMetNM n m := by
  by_cases h1 : m = 1
  · subst m
    rw [(NM.one_label s hn).1,(NM.one_label s hn).2]
  · have h2 : 2 ≤ m := by omega
    refine le_antisymm (NM.comparison s hn hm) ?_
    rw [boundary_metric hn h2 h]
    exact NM.bin_le s hn h2

end Voting
