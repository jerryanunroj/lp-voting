import Voting.SmallThree

/-! Appendix F.1. The three-cycle, with or without an arbitrary ballot
and its reverse, has equal first and last counts. The three-candidate test then
gives the exact lower bound for three and five voters. -/
noncomputable section
namespace Voting.Cycle
open Tri
abbrev Label := Fin 3

def ranks : Label → Label → ℕ := ![![0,1,2],![2,0,1],![1,2,0]]
def profile : Profile Label Label :=
  ⟨ranks,show ∀ i, Function.Injective (ranks i) from
    fun i a b => by revert i a b; decide⟩

theorem counts (a : Label) : firsts profile a = 1 ∧ lasts profile a = 1 := by
  fin_cases a <;>
    simp only [firsts,lasts,cnt,Label,Fin.sum_univ_succ] <;>
    norm_num [first,last,bit,profile,Profile.pref,ranks,
      Fin.forall_fin_succ,Label]

theorem matched : Matched profile := fun i => (counts i).1.trans (counts i).2.symm
theorem all_first : AllFirst profile := fun i => (counts i).1.symm ▸ (by norm_num : (0:ℝ) < 1)

def extended (r : Label ≃ Label) : Profile (Label ⊕ Bool) Label where
  rank i a := match i with
    | .inl j => profile.rank j a
    | .inr true => (r a).val
    | .inr false => 2 - (r a).val
  inj := by
    rintro (j|b) a c h
    · exact profile.inj j h
    · apply r.injective
      apply Fin.ext
      cases b <;> simp only at h <;> omega

theorem reverse_pair (r : Label ≃ Label) : Matched (extended r) := by
  intro a
  have h : first (extended r) a (.inr true) ↔ last (extended r) a (.inr false) := by
    simp only [first,last,Profile.pref,extended]
    exact forall_congr' fun x => by omega
  have h' : first (extended r) a (.inr false) ↔ last (extended r) a (.inr true) := by
    simp only [first,last,Profile.pref,extended]
    exact forall_congr' fun x => by omega
  unfold firsts lasts cnt
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_bool,h,h']
  exact congrArg₂ (· + ·) (matched a) (add_comm _ _)

theorem five_value (r : Label ≃ Label) : Optimal (extended r) 2 :=
  (matched_lottery _ (by decide) (by decide) (reverse_pair r)).1

end Voting.Cycle

namespace Voting.Tri

/-- `D_Met(n,3) = 2` for three to six voters. -/
theorem small_value {k : ℕ} (hl : 3 ≤ k) (hu : k ≤ 6) : DMetNM k 3 = 2 := by
  apply le_antisymm
  · refine NM.dm_le (by omega) (by decide) ?_
    intro V C _ _ _ _ p hv hc
    exact small_three p hc (hv ▸ hu)
  have he : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · apply NM.le_dm
    intro D hd
    obtain ⟨P,hP⟩ := hd _ _ Cycle.profile (by decide) (by decide)
    exact (matched_lottery Cycle.profile (by decide) (by decide) Cycle.matched).1.2 D P hP
  · simpa [binary] using NM.bin_le_met (n := 4) (m := 3) (by decide) (by decide)
  · apply NM.le_dm
    intro D hd
    let r := Equiv.refl Cycle.Label
    obtain ⟨P,hP⟩ := hd _ _ (Cycle.extended r) (by decide) (by decide)
    exact (Cycle.five_value r).2 D P hP
  · simpa [binary] using NM.bin_le_met (n := 6) (m := 3) (by decide) (by decide)

end Voting.Tri
