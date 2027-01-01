import Voting.Construct

/-! Section 5.3 and Appendix C. The limiting election at the scale at which the largest
candidate radius is one. All candidates then have locations, and the inequalities
in (chains) are equalities almost surely. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Voting

namespace Trial
variable {V C X : Type} [Fintype V] [Fintype C] {p : Profile V C}
  [NormedAddCommGroup X] [NormedSpace ℝ X] (t : Trial p X)
open Sample

/-- The gaps in the two ballot comparisons at the end of Appendix C. -/
theorem gap_bs (w : Sample p) : ‖t.voter (v w) - t.loc (s w)‖ -
    ‖t.voter (v w) - t.loc (b w)‖ ∈ Icc 0 (t.err w) := by
  rw [norm_voter_sub,norm_voter_sub]
  have := t.gerr w
  unfold g at this
  constructor <;> linarith [t.rank (bs w),t.above (v w) (s w)]
theorem gap_cf (w : Sample p) : ‖t.voter (v w) - t.loc (f w)‖ -
    ‖t.voter (v w) - t.loc (c w)‖ ∈ Icc 0 (t.err w) := by
  rw [norm_voter_sub,norm_voter_sub]
  have := t.herr w
  unfold h at this
  constructor <;> linarith [t.rank (cf w),t.above (v w) (f w),t.below (v w) (c w)]
end Trial

namespace Run
open Sample
variable (l : Run)

/-- The location of a candidate of finite radius. -/
abbrev place (j : Seq U l.C) : Ultra U l.E := l.point (fun _ => id) j

theorem independent : ProbabilityTheory.IndepFun l.voter
    (fun ω : l.Ω => l.place (lift U (fun _ => b) ω)) l.μ := by
  have h := independent_lift U (fun k => (l.t k).law) hU (fun _ => v) (fun _ => b)
    fun k A B => by
      have h := (l.t k).independent (fun j => bit (j ∈ B)) (fun i => bit (i ∈ A))
      simp only [mul_comm (bit (b _ ∈ B)),← bit_and] at h
      exact h.trans (mul_comm _ _)
  exact h.comp (φ := fun i : Seq U l.V => Ultra.mk U fun k => (l.t k).voter (i k))
    (measurable_point U fun k => (l.t k).voter) (l.measurable_label _)

/-- The limiting election of `q`-balanced profiles whose largest candidate radius is one. -/
def limit (hr : ∀ k j, ‖(l.t k).loc j‖ ≤ 1) (hu : ∀ k, ∃ j, ‖(l.t k).loc j‖ = 1) (q : ℝ)
    (hq : ∀ k i j, i ≠ j → q ≤ (l.t k).W.law fun v => (l.p k).pref v i j) : Limit where
  toLabels := l.labels (fun _ => id) (fun _ => rfl)
  b ω := l.place (lift U (fun _ => b) ω)
  hb := (l.measurable_label _).comp (measurable_lift U _)
  q := q
  K := range l.place
  zero_mem := ⟨_,l.point_a fun _ => rfl⟩
  b_mem _ := mem_range_self _
  S_mem _ := mem_range_self _
  C_mem _ := mem_range_self _
  F_mem _ := mem_range_self _
  radius := by
    rintro _ ⟨j,rfl⟩
    exact le_of_tendsto (Ultra.tendsto_norm ⟨1,.of_forall fun k => hr k (j k)⟩)
      (.of_forall fun k => hr k (j k))
  top := by
    choose j hj using hu
    refine ⟨_,mem_range_self j,tendsto_nhds_unique
      (Ultra.tendsto_norm ⟨1,.of_forall fun k => hr k (j k)⟩) ?_⟩
    simp only [id,hj,tendsto_const_nhds]
  indep := l.independent
  equal := by
    change ∀ᵐ ω ∂l.μ, _
    filter_upwards [l.ae_voter,l.ae_err] with ω hv he
    have hb (j : ∀ k, l.C k) : Ultra.Bdd U fun k => (l.t k).loc (j k) :=
      ⟨1,.of_forall fun k => hr k (j k)⟩
    have lim {g : ℕ → ℝ} {x : ℝ} (hg : Tendsto g U (𝓝 x))
        (h : ∀ k, g k ∈ Icc 0 ((l.t k).err (ω k))) : x = 0 :=
      tendsto_nhds_unique hg (squeeze_zero (fun k => (h k).1) (fun k => (h k).2) he)
    have hd (j : ∀ k, l.C k) := Ultra.tendsto_dist hv (hb j)
    have hn (j : ∀ k, l.C k) := Ultra.tendsto_norm (hb j)
    have h0 := Ultra.tendsto_norm hv
    have h1 := lim ((hd _).sub (hd _)) fun k => (l.t k).gap_bs (ω k)
    have h2 := lim ((h0.add (hn _)).sub (hd _)) fun k => (l.t k).gap_s (ω k)
    have h3 := lim ((h0.add (hd _)).sub (hn _)) fun k => by
      simpa only [norm_sub_rev] using (l.t k).gap_c (ω k)
    have h4 := lim ((hd _).sub (hd _)) fun k => (l.t k).gap_cf (ω k)
    have h5 := lim ((h0.add (hn _)).sub (hd _)) fun k => (l.t k).gap_f (ω k)
    exact ⟨(sub_eq_zero.mp h1).symm,(sub_eq_zero.mp h2).symm,(sub_eq_zero.mp h3).symm,
      (sub_eq_zero.mp h4).symm,(sub_eq_zero.mp h5).symm⟩
  balance := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    refine l.share_le ⟨1,.of_forall fun k => hr k (i k)⟩ ⟨1,.of_forall fun k => hr k (j k)⟩ ?_
    have hne : ∀ᶠ k in U, i k ≠ j k := Ultrafilter.eventually_not.mpr fun h =>
      hij (Ultra.mk_congr (h.mono fun k hk => by simp only [hk]))
    exact hne.mono fun k hk => hq k _ _ hk
end Run

end Voting
