import Voting.CityBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Appendix E. If every strict realization of a profile in a metric space is a limit of
realizations in `ℓ_s`, then a metric lower bound for this profile passes to `ℓ_s`. This applies
as `s → ∞` and, with three candidates, as `s → 1`. -/
noncomputable section
open Filter Topology
namespace Voting
variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C]

/-- Every voter's distances are strictly ordered as in the reported ranking. -/
def Scene.Sharp {p : Profile V C} {X : Type} [MetricSpace X] (x : Scene p X) : Prop :=
  ∀ i b c, b ≠ c → p.pref i b c → dist (x.v i) (x.z b) < dist (x.v i) (x.z c)

/-- The set of weights of the lotteries on `C`. -/
def weightSet (C : Type) [Fintype C] : Set (C → ℝ) := {w | (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1}

theorem weightSet_compact (C : Type) [Fintype C] : IsCompact (weightSet C) := by
  apply (isCompact_univ_pi fun _ : C => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun c _ => continuous_apply c) continuous_const)
  · intro w hw c _
    exact ⟨hw.1 c,hw.2 ▸ Finset.single_le_sum (fun c _ => hw.1 c) (Finset.mem_univ c)⟩

/-- Realizations in `ℓ_s` with almost the same voter-candidate distances exist along `l`. -/
def Scene.Near {p : Profile V C} {X : Type} [MetricSpace X] (l : Filter ℝ) (x : Scene p X) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l, ∃ (d : ℕ) (y : Scene p (Space s d)),
    ∀ v c, |dist (y.v v) (y.z c) - dist (x.v v) (x.z c)| ≤ ε

omit [Fintype C] in
theorem Scene.cost_near {p : Profile V C} {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (x : Scene p X) (y : Scene p Y) {ε : ℝ}
    (h : ∀ v c, |dist (y.v v) (y.z c) - dist (x.v v) (x.z c)| ≤ ε) (c : C) :
    |y.cost c - x.cost c| ≤ ε := by
  unfold Scene.cost
  rw [← Lot.sub,abs_le]
  exact ⟨Lot.ge _ fun v => (abs_le.mp (h v c)).1,Lot.le _ fun v => (abs_le.mp (h v c)).2⟩

/-- A profile without a metric guarantee `D` has no guarantee `D` in `ℓ_s` along `l`. -/
theorem eventually_no_guarantee {l : Filter ℝ} {p : Profile V C} {D : ℝ}
    (hs : ∀ P : Lot C, (∀ (X : Type) [MetricSpace X] (x : Scene p X), x.Sharp →
      ∀ a, P.E x.cost ≤ D * x.cost a) → General D p P)
    (hn : ∀ (X : Type) [MetricSpace X] (x : Scene p X), x.Sharp → x.Near l)
    (hno : ¬∃ P : Lot C, General D p P) : ∀ᶠ s in l, ¬∃ P : Lot C, InLp s D p P := by
  -- Each lottery is bad for one realization, with a margin.
  have hw (P : weightSet C) : ∃ η : ℝ, 0 < η ∧ ∃ (X : Type) (_ : MetricSpace X)
      (x : Scene p X) (a : C), x.Sharp ∧ D * x.cost a + η < ∑ c, P.1 c * x.cost c := by
    by_contra! hh
    refine hno ⟨⟨P.1,P.2.1,P.2.2⟩,hs _ fun X _ x hx a => ?_⟩
    apply le_of_forall_pos_lt_add
    intro η hη
    have h := hh (η/2) (by positivity) X inferInstance x a hx
    change ∑ c, P.1 c * x.cost c < _
    linarith
  choose η hη X inst x a hx hlt using hw
  let O (P : weightSet C) : Set (weightSet C) :=
    {Q | D * (x P).cost (a P) + η P < ∑ c, Q.1 c * (x P).cost c}
  have hO (P) : IsOpen (O P) := isOpen_lt continuous_const
    (continuous_finsetSum _ fun c _ => ((continuous_apply c).comp continuous_subtypeVal).mul_const _)
  have : CompactSpace (weightSet C) := isCompact_iff_compactSpace.mp (weightSet_compact C)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun P _ => Set.mem_iUnion.mpr ⟨P,hlt P⟩)
  have hev : ∀ᶠ s in l, ∀ P ∈ t, ∃ (d : ℕ) (y : Scene p (Space s d)), ∀ v c,
      |dist (y.v v) (y.z c) - dist ((x P).v v) ((x P).z c)| ≤ η P / (1+|D|) :=
    (eventually_all_finset t).mpr fun P _ => hn _ _ (hx P) _ (div_pos (hη P) (by positivity))
  filter_upwards [hev] with s hs' ⟨P,hP⟩
  obtain ⟨Q,hQ,hm⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (⟨P.w,P.nn,P.total⟩ : weightSet C)))
  obtain ⟨d,y,hy⟩ := hs' Q hQ
  have hc := (x Q).cost_near y hy
  have h1 := hP d y (a Q)
  have h2 : P.E (x Q).cost ≤ P.E y.cost + η Q / (1+|D|) := by
    rw [← Lot.const P (η Q / (1+|D|)),← Lot.add]
    exact P.mono fun c => by linarith [(abs_le.mp (hc c)).1]
  have h3 : D * y.cost (a Q) ≤ D * (x Q).cost (a Q) + |D| * (η Q / (1+|D|)) := by
    have : D * (y.cost (a Q) - (x Q).cost (a Q)) ≤ |D| * (η Q / (1+|D|)) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _))
    linarith
  have h4 : η Q / (1+|D|) + |D| * (η Q / (1+|D|)) = η Q := by
    field_simp
  have h5 : D * (x Q).cost (a Q) + η Q < P.E (x Q).cost := hm
  linarith

/-- A sharp realization stays a realization after a small change of the distances. -/
theorem Scene.Sharp.near {p : Profile V C} {X : Type} [MetricSpace X] {x : Scene p X}
    (hx : x.Sharp) {l : Filter ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l,
      ∃ (d : ℕ) (f : V → Space s d) (g : C → Space s d),
        ∀ v c, |dist (f v) (g c) - dist (x.v v) (x.z c)| ≤ ε) : x.Near l := by
  classical
  -- One positive lower bound for all gaps between distances.
  obtain ⟨κ,hκ,hgap⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ i b c, b ≠ c → p.pref i b c →
      dist (x.v i) (x.z b) + κ ≤ dist (x.v i) (x.z c) := by
    let gapAt (t : V × C × C) : ℝ := if t.2.1 ≠ t.2.2 ∧ p.pref t.1 t.2.1 t.2.2 then
      dist (x.v t.1) (x.z t.2.2) - dist (x.v t.1) (x.z t.2.1) else 1
    have hpos (t) : 0 < gapAt t := by
      unfold gapAt
      split_ifs with h
      · exact sub_pos.mpr (hx _ _ _ h.1 h.2)
      · exact one_pos
    rcases isEmpty_or_nonempty C with hC|hC
    · exact ⟨1,one_pos,fun _ b => (hC.false b).elim⟩
    · obtain ⟨t,ht⟩ := Finite.exists_min gapAt
      refine ⟨gapAt t,hpos t,fun i b c hb hc => ?_⟩
      have := ht (i,b,c)
      rw [show gapAt (i,b,c) = _ from ite_eq_left ⟨hb,hc⟩] at this
      linarith
  intro ε hε
  filter_upwards [h (min ε (κ/2)) (lt_min hε (by positivity))] with s ⟨d,f,g,hf⟩
  refine ⟨d,⟨f,g,fun i b c hbc => ?_⟩,fun v c => (hf v c).trans (min_le_left _ _)⟩
  by_cases he : b = c
  · rw [he]
  · have h1 := (abs_le.mp ((hf i b).trans (min_le_right _ _))).2
    have h2 := (abs_le.mp ((hf i c).trans (min_le_right _ _))).1
    linarith [hgap i b c he hbc]

/-! ### Large exponents -/

/-- The `ℓ_s` norm lies between the largest coordinate and `d^(1/s)` times it. -/
theorem Space.norm_bounds {s : ℝ} (hs : 1 ≤ s) {d : ℕ} (x : Space s d) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ i, |x i| ≤ M) (heq : ∃ i, |x i| = M) : M ≤ ‖x‖ ∧ ‖x‖ ≤ (d:ℝ)^(1/s) * M := by
  have hs0 : 0 < s := by linarith
  rw [Space.norm_eq hs]
  have hM' : (M^s)^(1/s) = M := by
    rw [← Real.rpow_mul hM,mul_one_div_cancel hs0.ne',Real.rpow_one]
  constructor
  · obtain ⟨i,hi⟩ := heq
    calc M = (M^s)^(1/s) := hM'.symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by
          rw [← hi]
          exact Finset.single_le_sum (f := fun j => |x j|^s) (fun j _ => by positivity)
            (Finset.mem_univ i)) (by positivity)
  · calc _ ≤ ((d:ℝ) * M^s)^(1/s) := by
          apply Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => by positivity) _ (by positivity)
          refine (Finset.sum_le_sum fun j _ =>
            Real.rpow_le_rpow (abs_nonneg _) (hle j) hs0.le).trans_eq ?_
          simp
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity),hM']

/-- Appendix E.1: the coordinates are the distances to all locations. -/
theorem Scene.Sharp.large {p : Profile V C} {X : Type} [MetricSpace X] {x : Scene p X}
    (hx : x.Sharp) : x.Near atTop := by
  apply hx.near
  intro ε hε
  let e := (Fintype.equivFin (V ⊕ C)).symm
  let N := Fintype.card (V ⊕ C)
  let q : V ⊕ C → X := Sum.elim x.v x.z
  -- A common bound for the distances.
  obtain ⟨B,hB⟩ : ∃ B : ℝ, ∀ i j, dist (q i) (q j) ≤ B := by
    obtain ⟨B,hB⟩ := (Set.finite_range fun t : (V ⊕ C) × (V ⊕ C) => dist (q t.1) (q t.2)).bddAbove
    exact ⟨B,fun i j => hB ⟨(i,j),rfl⟩⟩
  have hB0 : 0 ≤ B := (dist_nonneg).trans (hB (.inl (Classical.arbitrary V)) (.inl (Classical.arbitrary V)))
  have hN : (0:ℝ) < N := by
    have : Nonempty (V ⊕ C) := ⟨.inl (Classical.arbitrary V)⟩
    exact_mod_cast Fintype.card_pos
  have ht : Tendsto (fun s : ℝ => ((N:ℝ)^(1/s) - 1) * B) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => 1/s) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have := ((Real.continuousAt_const_rpow hN.ne').tendsto.comp h0).sub_const 1 |>.mul_const B
    simpa using this
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_ge_atTop 1] with s hs hs1
  let F (i : V ⊕ C) : Space s N := WithLp.toLp (expo s) fun k => dist (q i) (q (e k))
  refine ⟨N,fun v => F (.inl v),fun c => F (.inr c),fun v c => ?_⟩
  have hb := Space.norm_bounds hs1 (F (.inl v) - F (.inr c)) (M := dist (x.v v) (x.z c))
    dist_nonneg (fun k => abs_dist_sub_le _ _ _)
    ⟨e.symm (.inr c),by simp [F,q]⟩
  rw [dist_eq_norm,abs_le]
  constructor
  · linarith [hb.1]
  · have : ((N:ℝ)^(1/s) - 1) * dist (x.v v) (x.z c) ≤ ((N:ℝ)^(1/s) - 1) * B :=
      mul_le_mul_of_nonneg_left (hB (.inl v) (.inr c))
        (sub_nonneg.mpr (Real.one_le_rpow (by exact_mod_cast hN) (by positivity)))
    linarith [hb.2]

/-! ### Three candidates and exponents near one -/

/-- For fixed coordinates the `ℓ_s` distance is continuous in `s` at one. -/
theorem Space.tendsto_one {d : ℕ} (u v : Fin d → ℝ) :
    Tendsto (fun s : ℝ => dist (WithLp.toLp (expo s) u : Space s d) (WithLp.toLp (expo s) v))
      (𝓝[≥] 1) (𝓝 (dist (WithLp.toLp (expo 1) u : Space 1 d) (WithLp.toLp (expo 1) v))) := by
  rw [Space.dist_eq le_rfl]
  have hc : ContinuousAt (fun s : ℝ => (∑ i, |u i - v i|^s)^(1/s)) 1 := by
    apply ContinuousAt.rpow
    · exact tendsto_finsetSum _ fun i _ => (Real.continuousAt_const_rpow' one_ne_zero).tendsto
    · exact continuousAt_const.div continuousAt_id one_ne_zero
    · right; norm_num
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (Space.dist_eq hs _ _).symm

/-- Appendix E.2. -/
theorem Scene.Sharp.near_one {p : Profile V C} (hC : Fintype.card C = 3) {X : Type}
    [MetricSpace X] {x : Scene p X} (hx : x.Sharp) : x.Near (𝓝[≥] 1) := by
  apply hx.near
  intro ε hε
  obtain ⟨y,hy,_⟩ := city_block hC x
  have h (t : V × C) : ∀ᶠ s in 𝓝[≥] (1:ℝ),
      |dist (WithLp.toLp (expo s) (y.v t.1).ofLp : Space s 3) (WithLp.toLp (expo s) (y.z t.2).ofLp) -
        dist (x.v t.1) (x.z t.2)| ≤ ε := by
    have ht := Space.tendsto_one (y.v t.1).ofLp (y.z t.2).ofLp
    have he := (Metric.tendsto_nhds.mp ht) ε hε
    filter_upwards [he] with s hs
    rw [Real.dist_eq] at hs
    rw [← hy]
    exact hs.le
  filter_upwards [eventually_all.mpr h] with s hs
  exact ⟨3,fun v => WithLp.toLp _ (y.v v).ofLp,fun c => WithLp.toLp _ (y.z c).ofLp,
    fun v c => hs (v,c)⟩

/-- With three candidates, a guarantee in `ℓ_1` is a guarantee in all metric spaces. -/
theorem InLp.city {p : Profile V C} (hC : Fintype.card C = 3) {D : ℝ} {P : Lot C}
    (h : InLp 1 D p P) : General D p P := by
  intro X _ x a
  obtain ⟨y,hy,_⟩ := city_block hC x
  have hc : y.cost = x.cost := funext fun c => Lot.congr _ fun v => hy v c
  simpa only [hc] using h 3 y a

end Voting
