import Voting.Geometry
import Voting.Committee
import Voting.Few
import Voting.Mixture

/-! Theorem 2, Sections 3.1 and 3.6. Lemma 2 gives the committee and Proposition 1 the
lottery on it, and `one_mixture` combines it with the metric lotteries. -/
noncomputable section
open Set
namespace Voting

/-- A committee inside a set `J` of candidates, by Lemma 2 for the restriction to `J`. -/
theorem committee_inside {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ M : ℕ, ∀ (V C : Type) [Fintype V] [Nonempty V] (p : Profile V C) (J : Finset C),
      J.Nonempty → ∃ K : Finset C, K.Nonempty ∧ K ⊆ J ∧ K.card ≤ M ∧
        ∀ a ∈ J, (voters V).law (p.Objects K a) < ε := by
  obtain ⟨M,hM⟩ := small_committee h0 h1
  refine ⟨M,fun V C _ _ p J hJ => ?_⟩
  have := hJ.to_subtype
  obtain ⟨K,hK,hc,ho⟩ := hM V J (p.restrict J)
  refine ⟨K.map ⟨_,Subtype.val_injective⟩,hK.map,?_,(K.card_map _).trans_le hc,?_⟩
  · intro c hc
    obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hc
    exact c.property
  · intro a ha
    refine lt_of_eq_of_lt (Law.eq _ fun v => ?_) (ho ⟨a,ha⟩)
    simp [Profile.Objects,Profile.pref,Profile.restrict]

/-- A profile whose restrictions all have metric lotteries admits the choices of the rule. -/
theorem exists_slate {α β δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) (hδ' : δ ≤ 1) (T : ℕ) :
    ∃ (M : ℕ) (ηM : ℝ), 0 < ηM ∧ ηM < 1 ∧ ∀ (V C : Type) [Fintype V] [Nonempty V]
      [Fintype C] [Nonempty C] (p : Profile V C) (D η : ℝ), 2 + δ ≤ D → D ≤ 3 → η ≤ ηM →
        Hereditary ((1+η)*D) p →
          Nonempty (Slate p (Icc α β) T M (δ/30) ((1+η)*D) ((1-ηM)*D)) := by
  obtain ⟨M,hM⟩ := committee_inside (ε := δ/30) (by positivity) (by linarith)
  obtain ⟨ηM,h0,h1,hf⟩ := few_candidates (β := β) hα M hδ hδ'
  refine ⟨M,ηM,h0,h1,fun V C _ _ _ _ p D η hD hD' hη hp => ?_⟩
  obtain ⟨s⟩ := Survivors.exists_survivors p T
  obtain ⟨K,hK,hs,hc,ho⟩ := hM V C p (s.J (Fin.last T)) (s.nonempty _)
  have := hK.to_subtype
  choose P hP using fun t => (hp.restrict (s.J t)).self
  obtain ⟨Q,hQ⟩ := hf V K (p.restrict K) D (by simpa using hc) hD hD'
    ((hp.restrict K).mono (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  exact ⟨⟨s,K,hs,hc,fun a ha => (ho a ha).le,P,hP,Q,hQ⟩⟩

/-- Random favorite guarantees three on every restriction. -/
theorem hereditary_three {V C : Type} [Fintype V] [Nonempty V] (p : Profile V C) :
    Hereditary 3 p := fun B _ _ r _ _ _ => metric_three V B r

/-- Theorem 2 for all exponents in a compact interval at once. -/
theorem transfer {α β : ℝ} (hα : 1 < α) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p : Profile V C) (D : ℝ), 2 + δ ≤ D →
        Hereditary ((1+η)*D) p → ∃ P, Across (Icc α β) ((1-η)*D) p P := by
  have h0 : 0 < min δ 1 := lt_min hd one_pos
  have h1 : min δ 1 ≤ 1 := min_le_right _ _
  obtain ⟨M,ηM,hM,hM',hs⟩ := exists_slate (β := β) hα h0 h1 (rounds h0)
  obtain ⟨η,w,hη,hη',_,h⟩ := one_mixture (β := β) M hα h0 h1 (rounds_spec h0) hM hM'
  have hlt : η < 1 := hη'.trans_lt hM'
  refine ⟨η,hη,hlt,fun V C _ _ _ _ p D hD hp => ?_⟩
  have low : 2 + min δ 1 ≤ min D 3 :=
    le_min (by linarith [min_le_left δ 1]) (by linarith)
  have hp' : Hereditary ((1+η)*min D 3) p := by
    rcases le_total D 3 with hle|hle
    · rwa [min_eq_left hle]
    · rw [min_eq_right hle]
      exact (hereditary_three p).mono (by linarith)
  obtain ⟨S⟩ := hs V C p (min D 3) η low (min_le_right _ _) hη' hp'
  exact ⟨S.rule w,(h V C p _ low (min_le_right _ _) S).mono
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))⟩

end Voting
