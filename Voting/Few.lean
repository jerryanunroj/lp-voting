import Voting.Hereditary
import Voting.BallotDistribution

/-! Proposition 1 and Appendix B.2. A uniform improvement for few candidates. With at most
`M` candidates there are finitely many ballots, so the ballot distributions form a compact
set, and the improvement of Proposition 3 can be made uniform. -/
noncomputable section
open scoped Classical
open Set Filter Topology
namespace Voting

namespace Few
variable {U C X : Type} [Fintype U] [Fintype C]

section Domination
variable (W : Lot U) (q : Profile U C)

/-- Candidate `i` beats every other candidate on some ballot of positive weight. -/
def Kept (i : C) := ∀ j, ∃ u, 0 < W.w u ∧ q.pref u i j

omit [Fintype C] in
theorem kept_or (i : C) : Kept W q i ∨ ∃ j, j ≠ i ∧ ∀ u, 0 < W.w u → q.pref u j i := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  unfold Kept at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_,fun u hu => (q.total u j i).resolve_right (hj u hu)⟩
  rintro rfl
  obtain ⟨u,hu⟩ := W.exists_pos
  exact hj u hu (q.self u j)

/-- Every candidate is dominated, in the weak sense, by one who is kept. -/
theorem exists_kept (i : C) : ∃ a, Kept W q a ∧ ∀ u, 0 < W.w u → q.pref u a i := by
  obtain ⟨u,hu⟩ := W.exists_pos
  let s := Finset.univ.filter fun j => ∀ u, 0 < W.w u → q.pref u j i
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image s (q.rank u) ⟨i,by simp [s]⟩
  replace ha := (Finset.mem_filter.mp ha).2
  refine ⟨a,(kept_or W q a).resolve_right ?_,ha⟩
  rintro ⟨j,hj,hd⟩
  refine hj (q.anti (hd u hu) (hm j ?_))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u hu => q.trans (hd u hu) (ha u hu)⟩

end Domination

section Perturb
variable [MetricSpace X] {W W' : Lot U} {q : Profile U C} (x : Scene (q.active W') X)

/-- The distances of the located voters, and zero for the others. -/
def far (u : U) (c : C) : ℝ := if h : 0 < W'.w u then dist (x.v ⟨u,h⟩) (x.z c) else 0

omit [Fintype C] in
theorem far_nn (u : U) (c : C) : 0 ≤ far x u c := by
  unfold far; split <;> positivity

omit [Fintype C] in
theorem far_step (u : U) (a c : C) : far x u c ≤ far x u a + dist (x.z a) (x.z c) := by
  unfold far
  split
  · exact dist_triangle _ _ _
  · rw [zero_add]; exact dist_nonneg

omit [Fintype C] in
theorem far_cost (c : C) : x.costBy W'.onActive c = W'.E fun u => far x u c := by
  rw [← W'.onActive_E]
  exact Lot.congr _ fun u => (show far x u c = _ from dite_eq_left u.property).symm

omit [Fintype C] in
theorem far_pref {u : U} (hu : 0 < W'.w u) {b c : C} (h : q.pref u b c) :
    far x u b ≤ far x u c := by
  unfold far
  rw [dite_eq_left hu,dite_eq_left hu]
  exact x.comp ⟨u,hu⟩ b c h

/-- The cost of the voters who have positive weight in the limit `W`. -/
def main (W : Lot U) (c : C) := W.E fun u => far x u c
/-- The cost of the voters whose weight vanishes in the limit `W`. -/
def rest (W : Lot U) (c : C) := W'.E fun u => bit (¬ 0 < W.w u) * far x u c

omit [Fintype C] in
theorem main_nn (c : C) : 0 ≤ main x W c := W.ge fun u => far_nn x u c
omit [Fintype C] in
theorem rest_nn (c : C) : 0 ≤ rest x W c :=
  W'.ge fun u => mul_nonneg (bit_nn _) (far_nn x u c)

variable {ε r : ℝ}

omit [Fintype C] in
theorem cost_near (hr : ∀ u, 0 < W.w u → r ≤ W.w u) (hε : 0 ≤ ε)
    (hW : ∀ u, |W'.w u - W.w u| ≤ ε * r) (c : C) :
    (1-ε) * main x W c + rest x W c ≤ x.costBy W'.onActive c ∧
      x.costBy W'.onActive c ≤ (1+ε) * main x W c + rest x W c := by
  have e (t : ℝ) : t * main x W c + rest x W c =
      ∑ u, (t * W.w u + W'.w u * bit (¬ 0 < W.w u)) * far x u c := by
    simp only [main,rest,Lot.E,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have w (u) : (1-ε) * W.w u + W'.w u * bit (¬ 0 < W.w u) ≤ W'.w u ∧
      W'.w u ≤ (1+ε) * W.w u + W'.w u * bit (¬ 0 < W.w u) := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hW u)
    by_cases hu : 0 < W.w u
    · rw [bit_not (not_not.mpr hu)]
      have := mul_le_mul_of_nonneg_left (hr u hu) hε
      constructor <;> linarith
    · have h0 : W.w u = 0 := le_antisymm (not_lt.mp hu) (W.nn u)
      rw [bit_of hu,h0]
      constructor <;> linarith
  rw [far_cost,e,e]
  exact ⟨Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (w u).1 (far_nn x u c),
    Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (w u).2 (far_nn x u c)⟩

omit [Fintype C] in
/-- A contest with positive weight on one side bounds the distance between two candidates,
so voters of vanishing weight hardly matter. -/
theorem rest_near (hr : ∀ u, 0 < W.w u → r ≤ W.w u) (hr0 : 0 < r) (hε : 0 ≤ ε)
    (hpos : ∀ u, 0 < W.w u → 0 < W'.w u)
    (hW : ∀ u, |W'.w u - W.w u| ≤ ε * r) {a c : C} {u : U} (hu : 0 < W.w u)
    (h : q.pref u c a) :
    rest x W c ≤ rest x W a + 2 * Fintype.card U * ε * main x W a := by
  have hd : dist (x.z a) (x.z c) ≤ 2 * far x u a := by
    have hc := far_pref x (hpos u hu) h
    unfold far at hc ⊢
    rw [dite_eq_left (hpos u hu)] at hc ⊢
    rw [dite_eq_left (hpos u hu)] at hc
    linarith [dist_triangle_left (x.z a) (x.z c) (x.v ⟨u,hpos u hu⟩)]
  have hm : r * dist (x.z a) (x.z c) ≤ 2 * main x W a := by
    have h₁ : W.w u * far x u a ≤ main x W a :=
      Finset.single_le_sum (f := fun u => W.w u * far x u a)
        (fun u _ => mul_nonneg (W.nn u) (far_nn x u a)) (Finset.mem_univ u)
    linarith [mul_le_mul_of_nonneg_left hd hr0.le,
      mul_le_mul_of_nonneg_right (hr u hu) (far_nn x u a)]
  have hs : rest x W c ≤ rest x W a + ∑ _u : U, ε * r * dist (x.z a) (x.z c) := by
    simp only [rest,Lot.E,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : 0 < W.w v
    · rw [bit_not (not_not.mpr hv)]
      have : 0 ≤ ε * r * dist (x.z a) (x.z c) := by positivity
      linarith
    · have h0 : W.w v = 0 := le_antisymm (not_lt.mp hv) (W.nn v)
      have hv' : W'.w v ≤ ε * r := by
        have := (abs_le.mp (hW v)).2
        linarith
      rw [bit_of hv]
      linarith [mul_le_mul_of_nonneg_left (far_step x v a c) (W'.nn v),
        mul_le_mul_of_nonneg_right hv' (dist_nonneg (x := x.z a) (y := x.z c))]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hn : (0:ℝ) ≤ Fintype.card U * ε := by positivity
  linarith [mul_le_mul_of_nonneg_left hm hn]

end Perturb

variable {α β D : ℝ} {W : Lot U} {q : Profile U C}

/-- The loss from weights within `ε` of the limit, for `n` ballots. -/
def factor (n : ℕ) (H ε : ℝ) := ((1+ε)*H + 2*n*ε) / (1-ε)

theorem factor_small (n : ℕ) {H : ℝ} (hH : H < D) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ factor n H ε * factor n 1 ε < D := by
  have hc (H : ℝ) : ContinuousAt (factor n H) 0 := by
    have h₁ : Continuous fun ε : ℝ => (1+ε)*H + 2*n*ε := by fun_prop
    have h₂ : Continuous fun ε : ℝ => 1-ε := by fun_prop
    exact h₁.continuousAt.div h₂.continuousAt (by norm_num)
  have h0 (H : ℝ) : factor n H 0 = H := by simp [factor]
  have ht : Tendsto (fun ε => factor n H ε * factor n 1 ε) (𝓝 0) (𝓝 H) := by
    simpa only [h0,mul_one] using (hc H).tendsto.mul (hc 1).tendsto
  have he := (ht.eventually_lt_const hH).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨ε,h₁,h₂⟩ := (he.and (Ioo_mem_nhdsGT one_pos)).exists
  exact ⟨ε,h₂.1,h₂.2,h₁⟩

/-- The improvement for the limit distribution holds for all nearby distributions, even
when some contests are unanimous in the limit. -/
theorem near_limit [Nonempty C] (hα : 1 < α) (h : HereditaryBy W D q) (hD : 2 < D) :
    ∃ H : ℝ, H < D ∧ ∃ P : Lot C, ∃ ε : ℝ, 0 < ε ∧ ∀ W' : Lot U,
      (∀ u, |W'.w u - W.w u| ≤ ε) →
        AcrossBy W'.onActive (Icc α β) H (q.active W') P := by
  let B := {i // Kept W q i}
  have hB : Nonempty B := by
    obtain ⟨a,ha,-⟩ := exists_kept W q (Classical.arbitrary C)
    exact ⟨⟨a,ha⟩⟩
  obtain ⟨H,h1,hHD,Q,hQ⟩ := one_profile_active (β := β) hα W
    (q.pull (Subtype.val : B → C) Subtype.val_injective) (h.pull _ _) (.inl hD)
  obtain ⟨ε,hε,hε1,hf⟩ := factor_small (Fintype.card U) hHD
  -- the smallest positive weight
  obtain ⟨u₀,hu₀,hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun u => 0 < W.w u) W.w
    (by obtain ⟨u,hu⟩ := W.exists_pos; exact ⟨u,by simpa using hu⟩)
  let r := W.w u₀
  have hr0 : 0 < r := (Finset.mem_filter.mp hu₀).2
  have hr (u) (hu : 0 < W.w u) : r ≤ W.w u := hmin u (by simpa using hu)
  refine ⟨_,hf,Q.push Subtype.val,ε*r,mul_pos hε hr0,fun W' hW s hs d x i => ?_⟩
  have hpos (u) (hu : 0 < W.w u) : 0 < W'.w u := by
    have := (abs_le.mp (hW u)).1
    nlinarith [hr u hu]
  have hn : (0:ℝ) ≤ 2 * Fintype.card U * ε := by positivity
  have h1ε : 0 < 1-ε := by linarith
  have key {G : ℝ} (hG : 1 ≤ G) (a : C) :
      ((1+ε)*G + 2*Fintype.card U*ε) * main x W a + rest x W a ≤
        factor (Fintype.card U) G ε * x.costBy W'.onActive a := by
    have hF : 1 ≤ factor (Fintype.card U) G ε := by
      rw [factor,le_div_iff₀ h1ε]
      nlinarith
    have hF' : factor (Fintype.card U) G ε * (1-ε) = (1+ε)*G + 2*Fintype.card U*ε :=
      div_mul_cancel₀ _ h1ε.ne'
    have h₁ := mul_le_mul_of_nonneg_left (cost_near x hr hε.le hW a).1 (zero_le_one.trans hF)
    have h₂ := mul_le_mul_of_nonneg_right hF (rest_nn (W := W) x a)
    rw [← hF']
    linarith
  -- comparators who are kept
  have kept (a : B) : (Q.push Subtype.val).E (x.costBy W'.onActive) ≤
      factor (Fintype.card U) H ε * x.costBy W'.onActive a := by
    refine le_trans ?_ (key h1 a.val)
    rw [Lot.push_E]
    let y : Scene ((q.pull (Subtype.val : B → C) Subtype.val_injective).active W)
        (Space s d) := ⟨fun u => x.v ⟨u,hpos u u.property⟩,fun b => x.z b,
          fun u b c hbc => x.comp ⟨u,hpos u u.property⟩ b c hbc⟩
    have hy : y.costBy W.onActive = fun b : B => main x W b := by
      funext b
      rw [main,← W.onActive_E]
      exact Lot.congr _ fun u => (show far x u b = _ from
        dite_eq_left (hpos u u.property)).symm
    have h₁ := hQ s hs d y a
    rw [hy] at h₁
    have h₂ : Q.E (fun b : B => rest x W b) ≤
        rest x W a + 2 * Fintype.card U * ε * main x W a := Q.le fun b => by
      obtain ⟨u,hu,hp⟩ := b.property a
      exact rest_near x hr hr0 hε.le hpos hW hu hp
    have h₃ := Q.mono fun b : B => (cost_near x hr hε.le hW b.val).2
    rw [Lot.add,Lot.mul] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+ε by linarith)
    linarith
  -- all other comparators
  obtain ⟨a,ha,hd⟩ := exists_kept W q i
  refine (kept ⟨a,ha⟩).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (key le_rfl i)) ?_
  · have h₁ := (cost_near x hr hε.le hW a).2
    have h₂ := rest_near x hr hr0 hε.le hpos hW hr0 (hd _ hr0)
    have h₃ : main x W a ≤ main x W i := by
      refine Finset.sum_le_sum fun u _ => ?_
      rcases (W.nn u).eq_or_lt with h0|hu
      · rw [← h0,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (far_pref x (hpos u hu) (hd u hu)) hu.le
    linarith [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1+ε by linarith)]
  · exact div_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) hn) h1ε.le

omit [Fintype C] in
/-- Limits of metric guarantees, along a convergent sequence of weights. -/
theorem hereditary_limit {w : ℕ → Lot U} {G : ℕ → ℝ} (h : ∀ k, HereditaryBy (w k) (G k) q)
    (hw : Tendsto (fun k => (w k).w) atTop (𝓝 W.w)) (hG : Tendsto G atTop (𝓝 D)) :
    HereditaryBy W D q := by
  intro B _ _ t f hf ht
  choose P hP using fun k => h k B t f hf ht
  obtain ⟨p,hp,φ,hφ,hlim⟩ := (isCompact_lotWeights B).tendsto_subseq
    (x := fun k => (P k).w) fun k => ⟨(P k).nn,(P k).total⟩
  refine ⟨⟨p,hp.1,hp.2⟩,fun X _ x a => ?_⟩
  have hc (c) : Tendsto (fun k => x.costBy (w (φ k)) c) atTop (𝓝 (x.costBy W c)) :=
    tendsto_finsetSum _ fun u _ =>
      (((continuous_apply u).tendsto _).comp (hw.comp hφ.tendsto_atTop)).mul_const _
  refine le_of_tendsto_of_tendsto' (f := fun k => (P (φ k)).E (x.costBy (w (φ k))))
    ?_ ((hG.comp hφ.tendsto_atTop).mul (hc a)) fun k => hP (φ k) X x a
  exact tendsto_finsetSum _ fun c _ => (((continuous_apply c).tendsto _).comp hlim).mul (hc c)

/-- A uniform improvement for all weights on a fixed finite set of ballots. -/
theorem uniform [Nonempty C] (hα : 1 < α) (q : Profile U C) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (W : Lot U) (D : ℝ), 2 + δ ≤ D → D ≤ 3 →
      HereditaryBy W ((1+η)*D) q →
        ∃ P, AcrossBy W.onActive (Icc α β) ((1-η)*D) (q.active W) P := by
  by_contra! hno
  let η (k : ℕ) : ℝ := 1 / ((k:ℝ)+2)
  have hη0 (k) : 0 < η k := by unfold η; positivity
  have hη1 (k) : η k < 1 := by
    unfold η
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hη : Tendsto η atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose w D hD hD' hh hn using fun k => hno (η k) (hη0 k) (hη1 k)
  obtain ⟨⟨v,E⟩,⟨hv,hE⟩,φ,hφ,hlim⟩ := ((isCompact_lotWeights U).prod
    (isCompact_Icc (a := 2+δ) (b := 3))).tendsto_subseq
      (x := fun k => ((w k).w,D k)) fun k => ⟨⟨(w k).nn,(w k).total⟩,hD k,hD' k⟩
  let W : Lot U := ⟨v,hv.1,hv.2⟩
  have hw : Tendsto (fun k => (w (φ k)).w) atTop (𝓝 W.w) :=
    (continuous_fst.tendsto _).comp hlim
  have hDl : Tendsto (fun k => D (φ k)) atTop (𝓝 E) := (continuous_snd.tendsto _).comp hlim
  have hηl := hη.comp hφ.tendsto_atTop
  have hher : HereditaryBy W E q := by
    refine hereditary_limit (fun k => hh (φ k)) hw ?_
    simpa using (hηl.const_add 1).mul hDl
  obtain ⟨H,hH,P,ε,hε,hP⟩ := near_limit (β := β) hα hher (by linarith [hE.1])
  have h₁ : ∀ᶠ k in atTop, ∀ u, |(w (φ k)).w u - W.w u| ≤ ε := by
    refine eventually_all.mpr fun u => ?_
    have := (((continuous_apply u).tendsto _).comp hw).eventually (Metric.closedBall_mem_nhds _ hε)
    exact this.mono fun k hk => hk
  have h₂ : Tendsto (fun k => (1 - η (φ k)) * D (φ k)) atTop (𝓝 E) := by
    simpa using (hηl.const_sub 1).mul hDl
  obtain ⟨k,hk₁,hk₂⟩ := (h₁.and (h₂.eventually_const_lt hH)).exists
  exact hn (φ k) P ((hP _ hk₁).mono hk₂.le)

/-- The metric guarantees of a profile pass to its ballot distribution. -/
theorem hereditary_law {V C' : Type} [Fintype V] [Nonempty V] [Fintype C'] {p : Profile V C'}
    (e : C ≃ C') (h : Hereditary D p) :
    HereditaryBy (ballotLaw (p.pull e e.injective)) D (ballots C) := by
  intro B _ _ t f hf ht
  obtain ⟨P,hP⟩ := h B (p.pull (e ∘ f) (e.injective.comp hf)) (e ∘ f)
    (e.injective.comp hf) fun _ _ => rfl
  refine ⟨P,fun X _ x a => ?_⟩
  let g := (p.pull e e.injective).ballot
  have := hP X ((x.assign g).reorder fun v b c hbc => by
    change t.rank (g v) b ≤ t.rank (g v) c
    rw [ht,ht]
    exact ((p.pull e e.injective).ballot_pref v (f b) (f c)).mpr hbc) a
  have hc : (x.assign g).costBy (voters V) = x.costBy (ballotLaw (p.pull e e.injective)) :=
    funext fun b => x.assign_cost g b
  rw [← hc]
  exact this

end Few
open Few

theorem few_exact {α β : ℝ} (hα : 1 < α) (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p : Profile V C) (D : ℝ), Fintype.card C = m → 2 + δ ≤ D → D ≤ 3 →
        Hereditary ((1+η)*D) p → ∃ P, Across (Icc α β) ((1-η)*D) p P := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · refine ⟨1/2,by norm_num,by norm_num,?_⟩
    intro V C _ _ _ _ p D hC
    exact (Fintype.card_ne_zero hC).elim
  have _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨η,h0,h1,h⟩ := uniform (β := β) hα (ballots (Fin m)) hd
  refine ⟨η,h0,h1,?_⟩
  intro V C _ _ _ _ p D hC hD hD' hp
  let e : Fin m ≃ C := (Fintype.equivFinOfCardEq hC).symm
  obtain ⟨P,hP⟩ := h (ballotLaw (p.pull e e.injective)) D hD hD' (hereditary_law e hp)
  have hP' := across_iff.mpr (lpFor_iff.mpr hP)
  refine ⟨P.push e,fun s hs d x a => ?_⟩
  have := hP' s hs d (x.pull e e.injective) (e.symm a)
  rw [Lot.push_E]
  exact this.trans_eq (congrArg (fun b => (1-η)*D * x.cost b) (e.apply_symm_apply a))

/-- Proposition 1. -/
theorem few_candidates {α β : ℝ} (hα : 1 < α) (M : ℕ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p : Profile V C) (D : ℝ), Fintype.card C ≤ M → 2 + δ ≤ D → D ≤ 3 →
        Hereditary ((1+η)*D) p → ∃ P, Across (Icc α β) ((1-η)*D) p P := by
  have _ := hd'
  induction M with
  | zero =>
    obtain ⟨η,h0,h1,h⟩ := few_exact (β := β) hα 0 hd
    exact ⟨η,h0,h1,fun V C _ _ _ _ p D hC => h V C p D (Nat.le_zero.mp hC)⟩
  | succ M ih =>
    obtain ⟨η,h0,h1,h⟩ := ih
    obtain ⟨η',h0',h1',h'⟩ := few_exact (β := β) hα (M+1) hd
    refine ⟨min η η',lt_min h0 h0',(min_le_left _ _).trans_lt h1,?_⟩
    intro V C _ _ _ _ p D hC hD hD3 hp
    have hD0 : 0 ≤ D := by linarith
    have up {κ : ℝ} (hk : min η η' ≤ κ) : Hereditary ((1+κ)*D) p :=
      hp.mono (mul_le_mul_of_nonneg_right (by linarith) hD0)
    have down {κ : ℝ} (hk : min η η' ≤ κ) : (1-κ)*D ≤ (1-min η η')*D :=
      mul_le_mul_of_nonneg_right (by linarith) hD0
    rcases Nat.le_succ_iff.mp hC with hC|hC
    · obtain ⟨P,hP⟩ := h V C p D hC hD hD3 (up (min_le_left _ _))
      exact ⟨P,hP.mono (down (min_le_left _ _))⟩
    · obtain ⟨P,hP⟩ := h' V C p D hC hD hD3 (up (min_le_right _ _))
      exact ⟨P,hP.mono (down (min_le_right _ _))⟩

end Voting
