import Voting.Transfer
import Voting.Example
import Voting.NormComparison

/-! Theorem 1 and its version for an interval of exponents (Sections 3.2 and 6). -/
noncomputable section
open Filter Topology Set
namespace Voting

/-- Section 3.2. One gap serves every class of elections whose metric optimum is at least
`2 + δ`. The rule is the same for all exponents in the interval. -/
theorem Scope.gap {α β : ℝ} (hα : 1 < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ S : Scope, 2 + δ ≤ S.dm → S.lp (Icc α β) (S.dm - γ) := by
  obtain ⟨η,h0,h1,h⟩ := transfer (β := β) hα hδ
  refine ⟨η,h0,h1,fun S hS V C _ _ _ _ p hp => ?_⟩
  have hm : S.met ((1+η)*S.dm) := S.above_inf (by nlinarith)
  obtain ⟨P,hP⟩ := h V C p S.dm hS (hm.inherit hp)
  exact ⟨P,hP.mono (by nlinarith)⟩

theorem Exact.gap {α β : ℝ} (hα : 1 < α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ (U : ℕ → Prop) (m : ℕ), 2 + δ ≤ Exact.dm U m →
      Exact.across (Icc α β) U m (Exact.dm U m - γ) := by
  obtain ⟨γ,h0,h1,h⟩ := Scope.gap (β := β) hα hδ
  refine ⟨γ,h0,h1,fun U m hm => ?_⟩
  rw [Exact.dm_eq] at hm ⊢
  exact (Exact.across_iff _ _ _ _).mpr (h _ hm)

/-- Section 6, "When `p` is not known exactly". One rule per number of candidates gains at
least `γ` for all exponents in the interval. -/
theorem interval_separation {α β : ℝ} (hα : 1 < α) :
    ∃ γ : ℝ, 0 < γ ∧ Scope.full.lp (Icc α β) (DMet - γ) ∧
      ∀ m, 3 ≤ m → Exact.across (Icc α β) (fun _ => True) m (DMetM m - γ) := by
  obtain ⟨γ,h0,_,h⟩ := Scope.gap (β := β) hα (δ := 1/83) (by norm_num)
  refine ⟨γ,h0,?_,fun m hm => ?_⟩
  · have := h Scope.full (by simpa using seven_all)
    simpa using this
  · have hs := seven_m hm
    rw [DMetM,Exact.dm_eq] at hs ⊢
    exact (Exact.across_iff _ _ _ _).mpr (h _ hs)

/-- Theorem 1. -/
theorem uniform_separation {s : ℝ} (hs : 1 < s) :
    ∃ γ : ℝ, 0 < γ ∧ DLp s ≤ DMet - γ ∧ ∀ m, 3 ≤ m → DLpM s m ≤ DMetM m - γ := by
  obtain ⟨γ,h0,h1,h2⟩ := interval_separation (β := s) hs
  have hmem : s ∈ Icc s s := ⟨le_rfl,le_rfl⟩
  have h2' (m) (hm : 3 ≤ m) : DLpM s m ≤ DMetM m - γ :=
    Exact.dl_le (n := 1) trivial one_pos (by omega) ((h2 m hm).lp hmem)
  refine ⟨γ,h0,?_,h2'⟩
  exact csInf_le ⟨1,fun d hd => by
    obtain ⟨_,_,⟨p⟩⟩ := exists_profile (n := 1) (m := 1) one_pos one_pos
    obtain ⟨P,hP⟩ := hd _ _ p
    exact hP.one⟩ fun V C _ _ _ _ p => (h1 V C p trivial).imp fun _ hP => hP s hmem

/-- The strict inequalities in the introduction. -/
theorem strict_chain {s : ℝ} (hs : 1 < s) : 2 < DLp s ∧ DLp s < DMet := by
  obtain ⟨γ,h0,h,_⟩ := uniform_separation hs
  exact ⟨by linarith [norms_lower_all hs.le],by linarith⟩

/-- Section 6. The constant in Theorem 1 tends to zero at both ends of the range. -/
theorem gap_vanishes {γ : ℝ → ℝ} (h0 : ∀ s, 1 < s → 0 < γ s)
    (h : ∀ s, 1 < s → DLpM s 3 ≤ DMetM 3 - γ s) :
    Tendsto γ atTop (𝓝 0) ∧ Tendsto γ (𝓝[>] 1) (𝓝 0) := by
  have h1 := (large_candidates (m := 3) (by norm_num)).const_sub (DMetM 3)
  have h2 := near_one_three.const_sub (DMetM 3)
  rw [sub_self] at h1 h2
  constructor
  · refine squeeze_zero' ?_ ?_ h1 <;> filter_upwards [eventually_gt_atTop 1] with s hs
    · exact (h0 s hs).le
    · linarith [h s hs]
  · refine squeeze_zero' ?_ ?_ h2 <;> filter_upwards [self_mem_nhdsWithin] with s hs
    · exact (h0 s hs).le
    · linarith [h s hs]

end Voting
