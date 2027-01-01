import Voting.Benchmark
import Voting.Threshold

/-! Sections 2.3 and 7.4. With at most two voters or at most two candidates the two domains
have identical optimal distortion. With an even electorate, two candidates
give a lower bound of two regardless of extra candidates. -/
noncomputable section
namespace Voting
open scoped Classical

namespace NM
variable {n m : ℕ} {D : ℝ}

/-- The favorite of a uniformly random voter guarantees `3-2/n`. -/
theorem dictatorship (_hn : 0 < n) : Met n m (3-2/(n:ℝ)) := by
  intro V C _ _ _ _ p hv _
  change Fintype.card V = n at hv
  have first (i : V) : ∃ b, ∀ a, p.pref i b a := by
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (p.rank i) Finset.univ_nonempty
    exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩
  choose b hb using first
  refine ⟨(voters V).push b,?_⟩
  intro X _ x a
  rw [Lot.push_E]
  have aux (i : V) :
      x.cost (b i) ≤ x.cost a + (2-2/(n:ℝ)) * dist (x.v i) (x.z a) := by
    have h1 (j) : dist (x.v j) (x.z (b i)) ≤ dist (x.v j) (x.z a) +
        (2-2*bit (j=i)) * dist (x.v i) (x.z a) := by
      by_cases he : j=i
      · subst j
        rw [bit_of rfl]
        linarith [x.comp i _ _ (hb i a)]
      · rw [bit_not he]
        linarith [x.comp i _ _ (hb i a),dist_triangle (x.v j) (x.z a) (x.z (b i)),
          dist_triangle (x.z a) (x.v i) (x.z (b i)),dist_comm (x.z a) (x.v i)]
    have he := (voters V).mono h1
    have ht : (voters V).E (fun j => bit (j=i)) = (n:ℝ)⁻¹ := by
      simp [voters,Lot.E,bit,hv]
    rw [Lot.add,Lot.mul',Lot.sub,Lot.const,Lot.mul,ht,← div_eq_mul_inv] at he
    exact he
  apply ((voters V).mono aux).trans
  rw [Lot.add,Lot.const,Lot.mul]
  change x.cost a + (2-2/(n:ℝ))*x.cost a ≤ (3-2/(n:ℝ))*x.cost a
  linarith

theorem one_voter (s : ℝ) (hm : 0 < m) : DLpNM s 1 m = 1 ∧ DMetNM 1 m = 1 := by
  apply exact_value s one_pos hm
  · have h := dictatorship (m := m) (n := 1) one_pos
    norm_num at h
    exact h
  · exact le_dl fun _ d => Exact.lp.one (U := fun i => i=1) rfl one_pos hm d

theorem one_label (s : ℝ) (hn : 0 < n) : DLpNM s n 1 = 1 ∧ DMetNM n 1 = 1 := by
  apply exact_value s hn one_pos
  · intro V C _ _ _ _ p _ hc
    obtain ⟨b,hb⟩ := Fintype.card_eq_one_iff.mp hc
    exact ⟨Lot.point b,fun X _ x a => by rw [Lot.point_E,hb a,one_mul]⟩
  · exact le_dl fun _ d => Exact.lp.one (U := fun i => i=n) rfl hn one_pos d


theorem two_met (hn : 0 < n) : Met n 2 (binary n) := by
  intro V C _ _ _ _ p hv hc
  let e := Fintype.equivFinOfCardEq hc
  let a := e.symm 0
  let b := e.symm 1
  have hab : a ≠ b := e.symm.injective.ne (by decide)
  have hall (c) : c = a ∨ c = b := by
    have : e c = 0 ∨ e c = 1 := by omega
    exact this.imp (fun h => e.injective (by simp [a,h])) (fun h => e.injective (by simp [b,h]))
  obtain ⟨j,_,he⟩ := voters_grid (fun i => p.pref i b a)
  change Fintype.card V = n at hv
  rw [hv] at he
  exact ⟨_,(Two.exact_pair p hab hall).enlarge (Two.factor_grid hn he)⟩

/-- The benchmark is a lower bound in every `ℓ_s`. -/
theorem bin_le (s : ℝ) (hn : 0 < n) (hm : 2 ≤ m) : binary n ≤ DLpNM s n m := by
  have := space_nontrivial s le_rfl
  refine le_dl fun d hd => ?_
  obtain ⟨V,C,_,_,_,_,p,hv,hc,_,h⟩ := obstruction hn hm
  obtain ⟨P,hP⟩ := hd V C p hv hc
  exact h (Space s 1) P d (fun x _ a => hP 1 x a)
theorem bin_le_met (hn : 0 < n) (hm : 2 ≤ m) : binary n ≤ DMetNM n m :=
  (bin_le 1 hn hm).trans (comparison 1 hn (by omega))

/-- Equation (Ln). -/
theorem two_labels (s : ℝ) (hn : 0 < n) : DLpNM s n 2 = binary n ∧ DMetNM n 2 = binary n :=
  exact_value s hn (by decide) (two_met hn) (bin_le s hn le_rfl)

theorem two_voters (s : ℝ) (hm : 2 ≤ m) : DLpNM s 2 m = 2 ∧ DMetNM 2 m = 2 := by
  apply exact_value s (by decide) (by omega)
  · have h := dictatorship (m := m) (n := 2) (by decide)
    norm_num at h
    exact h
  · simpa [binary] using bin_le (n := 2) s (by decide) hm

end NM
end Voting
