import Voting.Strict

/-! Appendix A.2. A perturbation within a fixed normed space. If a profile is realized with
strict comparisons, separating all the actors preserves any strict violation of a distortion
bound. No new dimensions are used. -/
noncomputable section
namespace Voting
open Filter Topology

variable {V C X : Type} [Fintype V] [Fintype C] [Nonempty V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
  {p : Profile V C}

/-- The distances between voters and candidates. -/
def Scene.matrix {Z : Type} [MetricSpace Z] (x : Scene p Z) (i : V) (b : C) :=
  dist (x.v i) (x.z b)

omit [Nonempty V] in
theorem perturb_locations (x : Scene p X)
    (hs : ∀ i b c, b ≠ c → p.pref i b c → dist (x.v i) (x.z b) < dist (x.v i) (x.z c))
    (test : (V ⊕ C → X) → Prop) (htest : ∀ᶠ d in 𝓝 (Sum.elim x.v x.z), test d) :
    ∃ y : Scene p X, y.strict ∧ test (Sum.elim y.v y.z) := by
  obtain ⟨u,hu⟩ := exists_ne (0:X)
  let idx := Fintype.equivFin (V ⊕ C)
  let w (b : V ⊕ C) : X := ((idx b).val : ℝ) • u
  have hw : Function.Injective w := by
    intro b c he
    apply idx.injective
    apply Fin.ext
    exact_mod_cast (smul_left_inj hu).mp he
  let f := Sum.elim x.v x.z
  let g (n : ℕ) (b : V ⊕ C) := f b + eta n • w b
  have ht (b) : Tendsto (fun n => g n b) atTop (𝓝 (f b)) := by
    simpa only [zero_smul,add_zero] using (eta_zero.smul_const (w b)).const_add (f b)
  have hi : ∀ᶠ n in atTop, ∀ b c, g n b = g n c → b = c := by
    simp only [eventually_all]
    intro b c
    by_cases he : f b = f c
    · exact .of_forall fun n h => hw ((smul_right_inj (eta_pos n).ne').mp
        (add_left_cancel (show f c + eta n • w b = f c + eta n • w c by
          change f b + eta n • w b = f c + eta n • w c at h
          rwa [he] at h)))
    · filter_upwards [((ht b).dist (ht c)).eventually_ne (dist_ne_zero.mpr he)] with n hn
      intro h
      exact (hn (dist_eq_zero.mpr h)).elim
  let d (n : ℕ) (i : V) (b : C) := dist (g n (.inl i)) (g n (.inr b))
  have hd (i b) : Tendsto (fun n => d n i b) atTop (𝓝 (dist (x.v i) (x.z b))) :=
    (ht (.inl i)).dist (ht (.inr b))
  have hr : ∀ᶠ n in atTop, ∀ i b c, b ≠ c → p.pref i b c → d n i b < d n i c := by
    simp only [eventually_all]
    intro i b c h he
    exact (hd i b).eventually_lt (hd i c) (hs i b c h he)
  have hd' : Tendsto g atTop (𝓝 f) := tendsto_pi_nhds.mpr ht
  obtain ⟨n,hn,hj,hk⟩ := (hi.and (hr.and (hd'.eventually htest))).exists
  let y : Scene p X := {
    v := fun i => g n (.inl i)
    z := fun b => g n (.inr b)
    comp := fun i b c h => by
      by_cases hb : b = c
      · rw [hb]
      · exact (hj i b c hb h).le }
  have he : Sum.elim y.v y.z = g n := by funext i; cases i <;> rfl
  refine ⟨y,⟨?_,hj⟩,by rw [he]; exact hk⟩
  rintro (i|b) (j|c) h <;> exact hn _ _ h

omit [Nonempty V] in
theorem perturb_test (x : Scene p X)
    (hs : ∀ i b c, b ≠ c → p.pref i b c → dist (x.v i) (x.z b) < dist (x.v i) (x.z c))
    (test : (V → C → ℝ) → Prop) (htest : ∀ᶠ d in 𝓝 x.matrix, test d) :
    ∃ y : Scene p X, y.strict ∧ test y.matrix := by
  let m (d : V ⊕ C → X) (i : V) (b : C) := dist (d (.inl i)) (d (.inr b))
  have ht : Continuous m := by unfold m; fun_prop
  exact perturb_locations x hs (fun d => test (m d))
    ((ht.tendsto _).eventually htest)

/-- A strict violation of a guarantee survives separating the actors. -/
theorem separate_actors (x : Scene p X)
    (hs : ∀ i b c, b ≠ c → p.pref i b c → dist (x.v i) (x.z b) < dist (x.v i) (x.z c))
    (P : Lot C) (D : ℝ) (a : C) (hl : D*x.cost a < P.E x.cost) :
    ∃ y : Scene p X, y.strict ∧ D*y.cost a < P.E y.cost := by
  let cost (d : V → C → ℝ) (b : C) := (voters V).E (fun i => d i b)
  have hc (b : C) : Tendsto (fun d => cost d b) (𝓝 x.matrix) (𝓝 (x.cost b)) := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (show Tendsto id (𝓝 x.matrix) (𝓝 x.matrix) from tendsto_id) i) b)).const_mul ((voters V).w i)
  have he : Tendsto (fun d => P.E (cost d)) (𝓝 x.matrix) (𝓝 (P.E x.cost)) :=
    tendsto_finsetSum Finset.univ fun b _ => (hc b).const_mul (P.w b)
  exact perturb_test x hs (fun d => D * cost d a < P.E (cost d))
    (((hc a).const_mul D).eventually_lt he hl)

end Voting
