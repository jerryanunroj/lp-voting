import Voting.Separation
import Voting.OneProfile
import Voting.FixedDimension
import Voting.FiniteProfiles

/-! Theorem 4. The sizes at which geometry helps, with one gap for all of them and for every
fixed dimension (Sections 7 and 7.4). -/
noncomputable section
open Set
namespace Voting

/-- Section 7.4 for three candidates and three or five voters. There the metric optimum is two
and `L_n` is smaller. -/
theorem odd_gap {α β : ℝ} (hα : 1 < α) {n : ℕ} (hn : n = 3 ∨ n = 5) :
    ∃ D : ℝ, D < 2 ∧ Exact.across (Icc α β) (fun i => i = n) 3 D := by
  have hmet : Exact.met (fun i => i = n) 3 2 := fun V C _ _ _ _ p hv hc =>
    Tri.small_three p hc (by omega)
  refine Exact.across_below (by omega) (by norm_num) fun V C _ _ _ _ p hv hc => ?_
  have hh : Hereditary 2 p := ((Exact.met_iff _ _ _).mp hmet).inherit ⟨hv,hc.le⟩
  obtain ⟨D,hD,P,hP⟩ := one_profile (β := β) hα (voters V) p (hereditaryBy_voters.mpr hh)
    (.inr ⟨n,by omega,by rcases hn with rfl|rfl <;> norm_num [binary],
      fun _ => ⟨1,by simp [voters,hv]⟩⟩)
  exact ⟨D,hD,P,hP⟩

/-- One gap for all sizes in the classification and for the comparisons of Theorem 1, with one
rule for all exponents in the interval. -/
theorem one_gap {α β : ℝ} (hα : 1 < α) :
    ∃ γ : ℝ, 0 < γ ∧ Scope.full.lp (Icc α β) (DMet - γ) ∧
      (∀ m, 3 ≤ m → Exact.across (Icc α β) (fun _ => True) m (DMetM m - γ)) ∧
      ∀ n m, Separates n m → Exact.across (Icc α β) (fun i => i = n) m (DMetNM n m - γ) := by
  obtain ⟨γ₁,h1,h1',h1''⟩ := interval_separation (β := β) hα
  obtain ⟨γ₂,h2,_,h2'⟩ := Exact.gap (β := β) hα (δ := 1/416) (by norm_num)
  obtain ⟨D₃,h3,h3'⟩ := odd_gap (β := β) hα (.inl rfl)
  obtain ⟨D₅,h5,h5'⟩ := odd_gap (β := β) hα (.inr rfl)
  let γ := min (min γ₁ γ₂) (min (2-D₃) (2-D₅))
  have g1 : γ ≤ γ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have g2 : γ ≤ γ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have g3 : γ ≤ 2-D₃ := (min_le_right _ _).trans (min_le_left _ _)
  have g5 : γ ≤ 2-D₅ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨γ,lt_min (lt_min h1 h2) (lt_min (by linarith) (by linarith)),
    h1'.mono (by linarith),fun m hm => (h1'' m hm).mono (by linarith),fun n m hs => ?_⟩
  by_cases h : m = 3 → 7 ≤ n
  · exact (h2' _ m (metric_above_two hs h)).mono (sub_le_sub_left g2 _)
  obtain ⟨rfl,hn⟩ := Classical.not_imp.mp h
  have hs' := separates_iff.mp hs
  rw [Tri.small_value hs.1 (by omega)]
  rcases (show n = 3 ∨ n = 5 by omega) with rfl|rfl
  · exact h3'.mono (by linarith)
  · exact h5'.mono (by linarith)

/-- Theorem 4. The constant comes first. The dimension is unrestricted, or fixed at any
`d ≥ 1`, with or without distinct locations and strict comparisons. -/
theorem election_sizes {s : ℝ} (hs : 1 < s) :
    ∃ γ : ℝ, 0 < γ ∧ DLp s ≤ DMet - γ ∧ (∀ m, 3 ≤ m → DLpM s m ≤ DMetM m - γ) ∧
      ∀ n m : ℕ, 0 < n → 0 < m →
        (DLpNM s n m < DMetNM n m ↔ Separates n m) ∧
        (∀ d, 1 ≤ d → (bySize s d n m < DMetNM n m ↔ Separates n m) ∧
          (strictSize s d n m < DMetNM n m ↔ Separates n m)) ∧
        (Separates n m → DLpNM s n m ≤ DMetNM n m - γ ∧
          ∀ d, 1 ≤ d → bySize s d n m ≤ DMetNM n m - γ ∧
            strictSize s d n m ≤ DMetNM n m - γ) := by
  obtain ⟨γ,h0,h1,h2,h3⟩ := one_gap (β := s) hs
  have hmem : s ∈ Icc s s := ⟨le_rfl,le_rfl⟩
  have hgap {n m} (hn : 0 < n) (hm : 0 < m) (h : Separates n m) :
      DLpNM s n m ≤ DMetNM n m - γ := NM.dl_le hn hm ((h3 n m h).lp hmem)
  refine ⟨γ,h0,?_,fun m hm => Exact.dl_le (n := 1) trivial one_pos (by omega)
    ((h2 m hm).lp hmem),fun n m hn hm => ⟨⟨fun h => ?_,fun h => by linarith [hgap hn hm h]⟩,
      fun d hd => ?_,fun h => ⟨hgap hn hm h,fun d hd => ?_⟩⟩⟩
  · exact csInf_le ⟨1,fun d hd => by
      obtain ⟨_,_,⟨p⟩⟩ := exists_profile (n := 1) (m := 1) one_pos one_pos
      obtain ⟨P,hP⟩ := hd _ _ p
      exact hP.one⟩ fun V C _ _ _ _ p => (h1 V C p trivial).imp fun _ hP => hP s hmem
  · by_contra hn'
    exact h.ne (boundary_lp s hn hm hn')
  · obtain ⟨c1,c2,_⟩ := size_chain (s := s) hd hn hm
    refine ⟨⟨fun h => ?_,fun h => by linarith [hgap hn hm h]⟩,
      ⟨fun h => ?_,fun h => by linarith [hgap hn hm h]⟩⟩
    · by_contra hn'
      exact h.ne (boundary_dimension hd hn hm hn').2
    · by_contra hn'
      exact h.ne (boundary_dimension hd hn hm hn').1
  · obtain ⟨c1,c2,_⟩ := size_chain (s := s) hd hn hm
    have := hgap hn hm h
    exact ⟨c2.trans this,c1.trans (c2.trans this)⟩

end Voting
