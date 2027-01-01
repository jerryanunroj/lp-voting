import Voting.Claims
import Voting.Lower
import Voting.CompactWeights
import Voting.Orders
import Voting.RuleSizes
import Voting.CandidateLimits
import Voting.Benchmark
import Voting.Compromise
import Voting.Seven
import Voting.CycleExample
import Voting.PlaneExample
import Voting.BallotDistribution
import Voting.Rounds
import Voting.LimitExists
import Voting.Remarks

/-!
# The Value of Geometry in Ordinal Voting

This file states the numbered results of the paper in manuscript order, followed by the
claims in the text and in the appendices that have no number. Each proof points to the
argument in the imported modules.

Names. The exponent `p` of the paper is `s` here, and `p` is a profile. The number `λ` of the
paper is `L`, so `D = 1 + 2 * L`. `General D p P` says that the lottery `P` guarantees `D` on
the profile `p` in every metric space, and `InLp s D p P` says the same for `ℓ_s^d` in every
dimension `d`. The optima `D_p`, `D_p(m)`, `D_p(n,m)` are `DLp s`, `DLpM s m`, `DLpNM s n m`,
and `DMet`, `DMetM m`, `DMetNM n m` are the optima in general metric spaces. These definitions
are in `Voting.Model` and `Voting.Exact`.
-/

noncomputable section
open Filter Topology Set MeasureTheory
namespace Voting.Paper

/-! ## Numbered results -/

/-- Theorem 1. Uniform separation. -/
theorem theorem1 {s : ℝ} (hs : 1 < s) :
    ∃ γ : ℝ, 0 < γ ∧ DLp s ≤ DMet - γ ∧ ∀ m : ℕ, 3 ≤ m → DLpM s m ≤ DMetM m - γ :=
  uniform_separation hs

/-- Lemma 1. Embedding finite sets. -/
theorem lemma1 {s : ℝ} (hs : 1 ≤ s) {N : ℕ} (_hN : 2 ≤ N) (d : ℕ) :
    (∀ x : Fin N → Space s d, ∃ y : Fin N → Space s (N*(N-1)/2),
      ∀ i j, dist (y i) (y j) = dist (x i) (x j)) ∧
    ∀ r : ℝ, r = 2 ∨ (s ≤ r ∧ r ≤ 2) → ∀ x : Fin N → Space r d,
      ∃ y : Fin N → Space s (N*(N-1)/2), ∀ i j, dist (y i) (y j) = dist (x i) (x j) :=
  ⟨embed_same hs,fun _ hr => by
    rcases hr with rfl|⟨h,h'⟩
    · exact embed_two hs
    · exact embed_between hs h h'⟩

/-- Theorem 2. Transfer. `p.restrict S` keeps every voter and the candidates in `S`. -/
theorem theorem2 {s : ℝ} (hs : 1 < s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] (p : Profile V C) (D : ℝ),
        2 + δ ≤ D →
        (∀ S : Finset C, S.Nonempty → ∃ P : Lot S, General ((1+η)*D) (p.restrict S) P) →
        ∃ P : Lot C, InLp s ((1-η)*D) p P := by
  obtain ⟨η,h0,h1,h⟩ := transfer (β := s) hs hδ
  exact ⟨η,h0,h1,fun V C _ _ _ _ p D hD hp =>
    (h V C p D hD (hereditary_iff_subsets.mpr hp)).imp fun _ hP => hP s ⟨le_rfl,le_rfl⟩⟩

/-- Lemma 2. Small committees. The set of voters who object to `K` in favor of `a` consists
of those who rank `a` above every member of `K`. -/
theorem lemma2 {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ M : ℕ, ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p : Profile V C), ∃ K : Finset C, K.Nonempty ∧ K.card ≤ M ∧
        ∀ a, (voters V).law (fun v => ∀ c ∈ K, ¬ p.pref v c a) < ε :=
  small_committee h0 h1

/-- Proposition 1. Few candidates. -/
theorem proposition1 {s : ℝ} (hs : 1 < s) {M : ℕ} (_hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] (p : Profile V C) (D : ℝ),
        Fintype.card C ≤ M → 2 + δ ≤ D → D ≤ 3 →
        (∀ S : Finset C, S.Nonempty → ∃ P : Lot S, General ((1+η)*D) (p.restrict S) P) →
        ∃ P : Lot C, InLp s ((1-η)*D) p P := by
  obtain ⟨η,h0,h1,h⟩ := few_candidates (β := s) hs M hδ hδ'
  exact ⟨η,h0,h1,fun V C _ _ _ _ p D hM hD hD' hp =>
    (h V C p D hM hD hD' (hereditary_iff_subsets.mpr hp)).imp fun _ hP => hP s ⟨le_rfl,le_rfl⟩⟩

open Election in
/-- Proposition 2. Near equality. A sequence of elections in `ℓ_s` is tight at `1 + 2L`
against `a`. In (a) and (b) the distance from `a` to `j`, relative to the cost of `a`, is
bounded away from zero, and `share e a j k` is the share of voters who rank `j` above `a`.
In (c) the smallest distance to the committee vanishes relative to the cost of `a`. -/
theorem proposition2 {s : ℝ} (hs : 1 < s) {e : ℕ → Election} (he : ∀ k, (e k).s = s)
    {a : Comparators e} {L : ℝ} (h : Tight e a L) (hD : 2 < 1 + 2*L) (hD' : 1 + 2*L ≤ 3) :
    (∀ j : Comparators e, Apart e a j →
      limsup (share e a j) atTop ≤ (1+L)/(1+2*L) ∧ (1+L)/(1+2*L) < 3/4) ∧
    (∀ (j : Comparators e) (q : ℝ), Apart e a j → 1/4 ≤ q → q < 1/3 →
      (∀ k, (e k).p.balanced q) → limsup (share e a j) atTop < 1 - (1+4*q)/7) ∧
    (∀ δ q : ℝ, 0 < δ → δ ≤ 1 → 2 + δ ≤ 1 + 2*L → 1/3 - δ/48 ≤ q →
      (∀ k, (e k).p.balanced q) → ∀ (K : ∀ k, Finset (e k).C) (hK : ∀ k, (K k).Nonempty),
        (∀ k, (voters (e k).V).law ((e k).p.Objects (K k) (a k)) ≤ δ/30) →
        Tendsto (fun k => (K k).inf' (hK k) (fun c => dist ((e k).x.z (a k)) ((e k).x.z c)) /
          (e k).x.cost (a k)) atTop (𝓝 0)) := by
  have hi (k) : (e k).s ∈ Icc s s := by rw [he]; exact ⟨le_rfl,le_rfl⟩
  have hL : 1/2 < L := by linarith
  have hL' : L ≤ 1 := by linarith
  refine ⟨fun j hj => ⟨h.first hs hi hL hL' hj,?_⟩,
    fun j q hj hq hq' hb => h.second hs hi hL hL' hq hq' hb hj,
    fun δ q hd hd' h2 hq hb K hK hO => ?_⟩
  · rw [div_lt_iff₀ (by linarith)]; linarith
  · obtain ⟨c,hc,ht⟩ := h.committee hs hi hd hd' h2 hL' hq hb K hO
    refine squeeze_zero (fun k => ?_) (fun k => ?_) ht
    · exact div_nonneg (Finset.le_inf' _ _ fun _ _ => dist_nonneg) ((e k).x.nn _)
    · exact div_le_div_of_nonneg_right (Finset.inf'_le _ (hc k)) ((e k).x.nn _)

open Election in
/-- Lemma 3. Moving a tight comparator. Round `t + 1` has the input profiles `(e k).p`, which
are `q_t`-balanced, with `q_0 = 0` for the first round, and draws the arcs with the threshold
`q_{t+1}`. A `Step` is an arc or stays at the same candidate, so the path from `a` through `b`
to `c` has at most two arcs. -/
theorem lemma3 {s : ℝ} (hs : 1 < s) {e : ℕ → Election} (he : ∀ k, (e k).s = s)
    {a b c : Comparators e} {L : ℝ} (h : Tight e a L) (hD : 2 < 1 + 2*L) (hD' : 1 + 2*L ≤ 3)
    (t : ℕ) (hb : ∀ k, (e k).p.balanced (threshold t))
    (hab : ∀ k, Step ((e k).p.arc (threshold (t+1))) (a k) (b k))
    (hbc : ∀ k, Step ((e k).p.arc (threshold (t+1))) (b k) (c k)) :
    Tendsto (fun k => dist ((e k).x.z (a k)) ((e k).x.z (c k)) / (e k).x.cost (a k))
        atTop (𝓝 0) ∧
      Tendsto (fun k => (e k).x.cost (c k) / (e k).x.cost (a k)) atTop (𝓝 1) :=
  h.move hs (fun k => by rw [he]; exact ⟨le_rfl,le_rfl⟩) (by linarith) (by linarith)
    (round_threshold t hb) hab hbc

/-- Lemma 4. Metric certificate. `R v b` is the law of the labels `(S,C,F)` given the voter
and the draw, and `frequency P R f j` is the unconditional probability that `f (S,C,F) = j`. -/
theorem lemma4 {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C} {a : C}
    {P : Lot C} {L : ℝ} (hL : 0 < L) :
    let frequency (R : V → C → Lot (C × C × C)) (f : C × C × C → C) (j : C) :=
      (voters V).E fun v => P.E fun b => (R v b).law fun z => f z = j
    (∀ (X : Type) [MetricSpace X] (x : Scene p X), P.E x.cost ≤ (1+2*L) * x.cost a) ↔
      ∃ R : V → C → Lot (C × C × C),
        (∀ v b z, 0 < (R v b).w z → p.pref v b z.1 ∧ p.pref v z.2.1 z.2.2) ∧
        ∀ j, frequency R (fun z => z.1) j + L * frequency R (fun z => z.2.2) j =
          bit (a = j) + L * frequency R (fun z => z.2.1) j :=
  conditional_certificate hL

/-- Lemma 5. Support. -/
theorem lemma5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    (x : E) {j : E} (hj : j ≠ 0) :
    (∀ t t' : ℝ, 0 < t → 0 < t' → ¬ (‖x - t • j‖ ≤ ‖x‖ ∧ ‖x - (-(t' • j))‖ ≤ ‖x‖)) ∧
    (‖x - j‖ ≤ ‖x‖ → ∀ t : ℝ, 1 ≤ t → ‖t • x - j‖ ≤ ‖t • x‖) :=
  ⟨fun _ _ => Supports.not_opposite hj,fun h _ => Supports.scale h⟩

/-- Proposition 3. One profile. `w` is a distribution over the rankings of `C`, and
`w.restrict S` is its restriction to `S`. The guarantees `MetricFor` and `LpFor` are over all
realizations by finitely many weighted voters. -/
theorem proposition3 {s : ℝ} (hs : 1 < s) {C : Type} [Fintype C] [Nonempty C]
    (w : Lot (Ranking C)) {D : ℝ}
    (h : ∀ S : Finset C, S.Nonempty → ∃ P : Lot S, MetricFor (w.restrict S) D P)
    (hD : 2 < D ∨ ∃ n : ℕ, 0 < n ∧ binary n < D ∧ ∀ σ, ∃ k : ℕ, w.w σ = k / n) :
    ∃ D' : ℝ, D' < D ∧ ∃ P : Lot C, LpFor {s} w D' P := by
  simpa only [Icc_self] using one_ballot_distribution (β := s) hs w h hD

/-- Lemma 6. Choosing the axis. `l` is a limiting election of `q`-balanced profiles, `l.K` the
set of candidate locations, and `l.β u`, `l.e u`, `l.θ u`, `l.z` are the shares in the paper. -/
theorem lemma6 (l : Limit) (hq : 1/4 ≤ l.q) (hL : 1/2 < l.L) :
    (∀ u ∈ l.K, ‖u‖ = 1 → ∀ t : ℝ, 0 < t → t • u ∈ l.K → t • u = u) ∧
    ∃ u ∈ l.K, ‖u‖ = 1 ∧ l.L * l.β u ≤ l.e u * (l.θ u + l.z) := by
  have hq0 : 0 < l.q := by linarith
  refine ⟨fun u hu h1 t ht hj => ?_,?_⟩
  · rw [l.on_ray hq0 hu h1 ht hj,one_smul]
  · obtain ⟨u,hu⟩ := l.exists_leading hq0 (by linarith)
    exact ⟨u,hu.mem,hu.unit,hu.lead⟩

/-- Lemma 7. Voters around the axis. In (b) the set `N` is a cone of points off the axis, and `N`
and `-N` are measurable sets of locations. In the constructed limiting election the
sigma-algebra on the locations is generated by the distances to points. It contains every cone
to which the paper applies (b). -/
theorem lemma7 (l : Limit) (hq : 1/4 ≤ l.q) (hL : 1/2 < l.L) {u : l.E} (hu : u ∈ l.K)
    (h1 : ‖u‖ = 1) (hlead : l.L * l.β u ≤ l.e u * (l.θ u + l.z)) :
    (l.L * l.θ u ≤ (1 - l.e u) * l.α u + (1 + l.L) * (l.ι u + l.z)) ∧
    (∀ N : Set l.E, MeasurableSet N → MeasurableSet {x | -x ∈ N} →
      (∀ t : ℝ, 0 < t → ∀ x ∈ N, t • x ∈ N) → (∀ x ∈ N, ∀ t : ℝ, x ≠ t • u) →
      l.e u * l.μ.real {ω | -l.v ω ∈ N} ≤ l.L * (l.μ.real {ω | l.v ω ∈ N} + l.z)) ∧
    (0 < l.χ u → l.q ≤ l.θ u + l.χ u) := by
  have hq0 : 0 < l.q := by linarith
  have hL0 : 0 < l.L := by linarith
  have h : l.Leading u := ⟨hu,h1,hlead⟩
  exact ⟨h.negative hq0 hL0,fun _ hN hN' hs ho => h.opposite hq0 hL0 hN hN' hs ho,
    h.off_positive hq0 hL0⟩

/-- Lemma 8. Loyal voters. A loyal voter is strictly closer to the comparator, which is at the
origin, than to every candidate of positive radius. The set `A` is an event of loyal voters. -/
theorem lemma8 (l : Limit) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hD : 2 + δ ≤ 1 + 2 * l.L)
    (hD' : 1 + 2 * l.L ≤ 3) (hq : 1/3 - δ/48 ≤ l.q) :
    ∃ A : Set l.Ω, MeasurableSet A ∧
      (∀ ω ∈ A, ∀ i ∈ l.K, i ≠ 0 → ‖l.v ω‖ < ‖l.v ω - i‖) ∧ 3 * δ / 80 ≤ l.μ.real A :=
  l.loyal hδ hδ' hD (by linarith) hq

/-- Theorem 3. Comparing norms. -/
theorem theorem3 :
    (∀ m : ℕ, 1 ≤ m → (∀ s r : ℝ, 1 ≤ s → s ≤ r → r ≤ 2 → DLpM r m ≤ DLpM s m) ∧
      ∀ s : ℝ, 1 ≤ s → DLpM 2 m ≤ DLpM s m) ∧
    (2.00216 ≤ DLpM 2 3 ∧ ∀ m : ℕ, 3 ≤ m → ∀ s : ℝ, 1 ≤ s → 2.00216 ≤ DLpM s m) ∧
    (∀ m : ℕ, 1 ≤ m → Tendsto (fun s => DLpM s m) atTop (𝓝 (DMetM m))) ∧
    Tendsto DLp atTop (𝓝 DMet) ∧ DLpM 1 3 = DMetM 3 ∧
    Tendsto (fun s => DLpM s 3) (𝓝[>] 1) (𝓝 (DMetM 3)) := by
  have hb (m : ℕ) (hm : 3 ≤ m) (s : ℝ) (hs : 1 ≤ s) : 2.00216 ≤ DLpM s m :=
    plane_number.le.trans (norms_lower hm hs)
  exact ⟨fun m hm => ⟨fun s r => norms_antitone hm,fun s => norms_two hm⟩,
    ⟨hb 3 le_rfl 2 (by norm_num),hb⟩,fun m hm => large_candidates hm,large_all,one_three,
    near_one_three⟩

/-- Theorem 4. Election sizes. The constant `γ` also serves in Theorem 1. The optimum
`bySize s d n m` is over all realizations in `ℓ_s^d`, and `strictSize s d n m` is over those
with distinct locations and strict comparisons. -/
theorem theorem4 {s : ℝ} (hs : 1 < s) :
    ∃ γ : ℝ, 0 < γ ∧ DLp s ≤ DMet - γ ∧ (∀ m, 3 ≤ m → DLpM s m ≤ DMetM m - γ) ∧
      ∀ n m : ℕ, 0 < n → 0 < m →
        let good := 3 ≤ n ∧ 3 ≤ m ∧ (n,m) ∉ ({(4,3),(6,3)} : Set (ℕ × ℕ))
        (DLpNM s n m < DMetNM n m ↔ good) ∧ (good → DLpNM s n m ≤ DMetNM n m - γ) ∧
        ∀ d, 1 ≤ d →
          ((bySize s d n m < DMetNM n m ↔ good) ∧ (good → bySize s d n m ≤ DMetNM n m - γ)) ∧
          ((strictSize s d n m < DMetNM n m ↔ good) ∧
            (good → strictSize s d n m ≤ DMetNM n m - γ)) := by
  obtain ⟨γ,h0,h1,h2,h⟩ := election_sizes hs
  refine ⟨γ,h0,h1,h2,fun n m hn hm => ?_⟩
  obtain ⟨h3,h4,h5⟩ := h n m hn hm
  exact ⟨h3,fun hg => (h5 hg).1,fun d hd => ⟨⟨(h4 d hd).1,fun hg => ((h5 hg).2 d hd).1⟩,
    ⟨(h4 d hd).2,fun hg => ((h5 hg).2 d hd).2⟩⟩⟩

/-- Lemma 9. Six inequalities. `wins p i b` counts the voters who rank `i` strictly above `b`,
`firsts` and `lasts` count first and last places, and `miss`, `live` are their complements. -/
theorem lemma9 {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C} {P : Lot C}
    {D : ℝ} (hm : Fintype.card C = 3) (hD : 1 ≤ D) :
    General D p P ↔ ∀ i, 0 ≤ (D-1) * Tri.miss p i - 2 * ∑ b, P.w b * Tri.wins p i b ∧
      0 ≤ (D-1) * Tri.live p i - 2 * Tri.lasts p i * P.w i :=
  Tri.six hm hD

/-- Proposition 4. Three-candidate test. The equalizer `x` and the number `Φ` are the unique
solution of the linear equations. At `Φ = 0` the equalizer is the only feasible lottery. -/
theorem proposition4 {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C) {D : ℝ} (hm : Fintype.card C = 3) (hn : 2 ≤ Fintype.card V)
    (hD : binary (Fintype.card V) ≤ D) (hD' : D ≤ 3) :
    ∃ (x : C → ℝ) (Φ : ℝ),
      (∑ i, x i = 1 ∧ ∀ i, (D-1) * Tri.miss p i - 2 * ∑ b, x b * Tri.wins p i b = Φ) ∧
      (∀ (y : C → ℝ) (z : ℝ), ∑ i, y i = 1 →
        (∀ i, (D-1) * Tri.miss p i - 2 * ∑ b, y b * Tri.wins p i b = z) → y = x ∧ z = Φ) ∧
      ((∃ P, General D p P) ↔ 0 ≤ Φ) ∧
      (Φ = 0 → ∃ P : Lot C, P.w = x ∧ General D p P ∧ ∀ Q, General D p Q → Q = P) := by
  refine ⟨Tri.equalizer p D,Tri.phi p D,⟨Tri.eq_total p D,Tri.common p D⟩,
    fun y z hy hz => Tri.unique p hy hz,Tri.cross p hm hn hD hD',fun hz => ?_⟩
  obtain ⟨⟨P,hP⟩,he⟩ := Tri.at_crossing p hm hn hD hD' hz
  exact ⟨P,he P hP,hP,fun Q hQ => Lot.eq_of_weights ((he Q hQ).trans (he P hP).symm)⟩

/-! ## Claims without a number, in manuscript order -/

/-- Section 1. The two benchmarks, `2 < D_p < D_Met`. -/
theorem between_benchmarks {s : ℝ} (hs : 1 < s) : 2 < DLp s ∧ DLp s < DMet := strict_chain hs

/-- Sections 1 and 6. For exponents in a closed interval, one rule per number of candidates
gains at least `γ` for all exponents at once. `Across I D p P` says that the lottery `P`
guarantees `D` in `ℓ_s` for every `s ∈ I`. -/
theorem exponent_interval {α β : ℝ} (hα : 1 < α) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] (p : Profile V C),
        ∃ P, Across (Icc α β) (DMet - γ) p P) ∧
      ∀ m : ℕ, 3 ≤ m →
        ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] (p : Profile V C),
          Fintype.card C = m → ∃ P, Across (Icc α β) (DMetM m - γ) p P := by
  obtain ⟨γ,h0,h1,h2⟩ := interval_separation (β := β) hα
  exact ⟨γ,h0,fun V C _ _ _ _ p => h1 V C p trivial,
    fun m hm V C _ _ _ _ p hc => h2 m hm V C p trivial hc⟩

/-- Section 1. No deterministic choice guarantees less than three, even on a line. -/
theorem deterministic_example : ∃ p : Profile (Fin 2) (Fin 2),
    ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] (a : Fin 2) (D : ℝ),
      Fixed.OK Y D p (Lot.point a) → 3 ≤ D := deterministic_lower

/-- Section 2.1. The optima are infima over rules that see only the reported orders. -/
theorem rules (s D : ℝ) :
    (MetricBound D ↔ ∃ R : OrdinalRule, ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C]
      [Nonempty C] (p : Profile V C), General D p (R V C p.pref)) ∧
    (LpBound s D ↔ ∃ R : OrdinalRule, ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C]
      [Nonempty C] (p : Profile V C), InLp s D p (R V C p.pref)) :=
  ⟨OrdinalRule.metric D,OrdinalRule.lp s D⟩

/-- Section 2.1. Every profile has a realization in every `ℓ_s` with `1 ≤ s < ∞`. -/
theorem realization {V C : Type} [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C) {s : ℝ}
    (hs : 1 ≤ s) : ∃ (d : ℕ) (x : Scene p (Space s d)), x.strict := p.realized hs

/-- Section 2.1 and Appendix A.2. Distinct locations and strict comparisons do not change the
guarantee of any lottery. -/
theorem ties {V C : Type} [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C) (D : ℝ)
    (P : Lot C) : (General D p P ↔ StrictGeneral D p P) ∧
      ∀ s : ℝ, 1 < s → (InLp s D p P ↔ StrictInLp s D p P) :=
  ⟨general_iff_strict D P,fun _ hs => inLp_iff_strict hs D P⟩

/-- Section 2.2. For the Condorcet cycle the uniform lottery is optimal in both models. The
optimum is two in general metric spaces and in `ℓ_1`, and less than two for `1 < s < ∞`. -/
theorem condorcet_cycle :
    General 2 Condorcet.profile (voters Condorcet.Label) ∧
    IsLeast {D | ∃ P, General D Condorcet.profile P} 2 ∧
    IsLeast {D | ∃ P, InLp 1 D Condorcet.profile P} 2 ∧
    ∀ s : ℝ, 1 < s → ∃ D < 2, IsLeast {D | ∃ P, InLp s D Condorcet.profile P} D ∧
      InLp s D Condorcet.profile (voters Condorcet.Label) :=
  ⟨cycle_metric,cycle_metric_optimal,cycle_city.2.2.2,fun _ => cycle_lp_optimal⟩

/-- Section 2.3. With two candidates the optimum in both models is `L_n`, which is `binary n`,
and it is two for an unrestricted electorate. -/
theorem two_candidate_benchmark (s : ℝ) :
    (∀ n : ℕ, 0 < n → DLpNM s n 2 = binary n ∧ DMetNM n 2 = binary n ∧
      binary n = if n % 2 = 0 then (2:ℝ) else 2 - 2/((n:ℝ)^2+1)) ∧
    DMetM 2 = 2 ∧ DLpM s 2 = 2 :=
  ⟨fun _ hn => ⟨(NM.two_labels s hn).1,(NM.two_labels s hn).2,rfl⟩,two_candidates s⟩

/-- Section 2.3. The lower bound `L_n` on a line and in every positive dimension, with any
further candidates, distinct locations and strict comparisons. -/
theorem line_bound (s : ℝ) {d n m : ℕ} (hd : 1 ≤ d) (hn : 0 < n) (hm : 2 ≤ m) :
    binary n ≤ strictSize s d n m := binary_le_strictSize hd hn hm

/-- Section 2.3, equation (squares). If a fraction `t` of the voters rank `a` above `b`, the
optimum on the line and in every metric space is `1/(t²+(1-t)²)`. The probability of `a` is
then `t²/(t²+(1-t)²)`. -/
theorem squares_rule {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C}
    {a b : C} (hab : a ≠ b) (hall : ∀ c, c = b ∨ c = a) :
    let t := p.share a b
    (∃ P : Lot C, General (1/(t^2+(1-t)^2)) p P) ∧
    ∀ (D : ℝ) (P : Lot C), (∀ (x : Scene p ℝ) (c : C), P.E x.cost ≤ D * x.cost c) →
      1/(t^2+(1-t)^2) ≤ D ∧ (D = 1/(t^2+(1-t)^2) → P.w a = t^2/(t^2+(1-t)^2)) :=
  ⟨⟨_,Two.exact_pair p hab.symm hall⟩,fun _ _ h => Two.optimal_pair p hab.symm hall h⟩

/-- Section 2.3, equation (support). If a share `t` of the voters rank `b` above `a`, these
bounds hold in every realization. -/
theorem support_bounds {V C X : Type} [Fintype V] [Nonempty V] [MetricSpace X] {p : Profile V C}
    (x : Scene p X) (a b : C) :
    p.share b a * dist (x.z a) (x.z b) ≤ 2 * x.cost a ∧
      x.cost b - x.cost a ≤ (1 - p.share b a) * dist (x.z a) (x.z b) :=
  ⟨x.close a b,(x.support (A := fun i => p.pref i b a) fun _ h => h).2⟩

/-- Section 2.3, equation (budget). First-place shares certify a guarantee for any number of
candidates. With two candidates the condition is also necessary. -/
theorem first_place_test {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C}
    {P : Lot C} {L : ℝ} (hL : 1 ≤ L) :
    let t (b : C) := (voters V).law fun v => ∀ c, p.pref v b c
    ((∀ b, 2 * (1 - t b) * P.w b ≤ (L-1) * t b) → General L p P) ∧
    (Fintype.card C = 2 → General L p P → ∀ b, 2 * (1 - t b) * P.w b ≤ (L-1) * t b) :=
  ⟨fun h => generalBy_voters.mp (first_budget hL h),fun hc => (budget_iff hc hL).mp⟩

/-- Section 2.3. The favorite of a uniformly random voter guarantees `3 - 2/n`. -/
theorem random_favorite {V C : Type} [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C)
    {b : V → C} (hb : ∀ v a, p.pref v (b v) a) :
    General (3 - 2/(Fintype.card V : ℝ)) p ((voters V).push b) := Voting.random_favorite p hb

/-- Section 2.3. If only `a` and `c` receive first-place votes and `a` has the share `t`, the
squares lottery on these two candidates guarantees `1/(t²+(1-t)²)`. -/
theorem two_favorites {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C}
    {a c : C} (hac : a ≠ c) (h : ∀ v, (∀ b, p.pref v a b) ∨ ∀ b, p.pref v c b) :
    let t := (voters V).law fun v => ∀ b, p.pref v a b
    ∃ P : Lot C, P.w a = t^2/(t^2+(1-t)^2) ∧ P.w c = 1 - t^2/(t^2+(1-t)^2) ∧
      General (1/(t^2+(1-t)^2)) p P := by
  refine ⟨_,?_,?_,Two.two_favorites (A := fun v => ∀ b, p.pref v a b) (a := a) (b := c)
    (fun _ hv => hv) fun v hv => (h v).resolve_left hv⟩ <;>
  simp [Lot.mix,Lot.point,bit,hac,hac.symm,star]

/-- Section 3.1. Deleting a candidate from a lottery can destroy its guarantee. The uniform
lottery guarantees two on the cycle, but without `C` it guarantees nothing below three. -/
theorem lottery_deletion : General 2 Condorcet.profile (voters Condorcet.Label) ∧
    (∀ v c, Condorcet.pair.rank v c = Condorcet.profile.rank v c.castSucc) ∧
    ∀ D : ℝ, 1 ≤ D → General D Condorcet.pair (voters (Fin 2)) → 3 ≤ D :=
  ⟨Condorcet.deletion.1,fun _ _ => rfl,Condorcet.deletion.2⟩

/-- Section 3.1. The optima are nondecreasing in the number of candidates, and the
unrestricted optimum is their supremum and their limit. -/
theorem candidate_limits (s : ℝ) :
    (MonotoneOn DMetM (Ici 1) ∧ IsLUB (DMetM '' Ici 1) DMet ∧ Tendsto DMetM atTop (𝓝 DMet)) ∧
    MonotoneOn (DLpM s) (Ici 1) ∧ IsLUB (DLpM s '' Ici 1) (DLp s) ∧
      Tendsto (DLpM s) atTop (𝓝 (DLp s)) := ⟨met_candidate_limit,lp_candidate_limit s⟩

/-- Section 3.2, equation (binary). The tests of a lottery, with `L = (D-1)/2`. -/
theorem tests {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C} {P : Lot C}
    {L : ℝ} (h : General (1+2*L) p P) (a : C) :
    P.E (fun b => ∑ v, bit (¬ p.pref v b a)) ≤ L * ∑ v, bit (¬ ∀ b, p.pref v a b) :=
  Cert.binary_sum h a

/-- Section 3.2. Seven voters force distortion at least `2 + 1/83` in general metric spaces,
and by copying this holds for every number of candidates from three on. -/
theorem seven_voters : 2 + 1/83 ≤ DMet ∧ ∀ m : ℕ, 3 ≤ m → 2 + 1/83 ≤ DMetNM 7 m ∧
    2 + 1/83 ≤ DMetM m := ⟨seven_all,fun _ hm => ⟨seven_nm hm,seven_m hm⟩⟩

/-- Section 3.2. The transfer theorem fails at `D = 2`. -/
theorem why_a_margin {n m : ℕ} (hn : 0 < n) (he : Even n) (hm : 2 ≤ m) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Nonempty V) (_ : Fintype C) (_ : Nonempty C)
      (p : Profile V C), Fintype.card V = n ∧ Fintype.card C = m ∧ Hereditary 2 p ∧
      ∀ (s : ℝ) (d : ℕ), 1 ≤ d → ∀ (P : Lot C) (H : ℝ),
        (∀ (x : Scene p (Space s d)) a, P.E x.cost ≤ H * x.cost a) → 2 ≤ H :=
  margin_needed hn he hm

/-- Section 3.3. The survivors of one elimination round at the threshold `q`. -/
theorem survivors {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C) (q : ℝ) :
    ∃ I : Finset C, I.Nonempty ∧ (p.restrict I).balanced q ∧
      ∀ a, ∃ b c, c ∈ I ∧ Step (p.arc q) a b ∧ Step (p.arc q) b c := p.choose_set q

/-- Section 3.3. The thresholds, and twelve rounds for the margin `1/83`. -/
theorem thresholds :
    threshold 1 = 1/4 ∧ (∀ t : ℕ, 1 ≤ t → threshold (t+1) = (1 + 4*threshold t)/7) ∧
    (∀ t : ℕ, 1 ≤ t → threshold t = 1/3 - 1/12*(4/7)^(t-1)) ∧
    1/3 - (1/83:ℝ)/48 ≤ threshold 12 ∧ ∀ t < 12, threshold t < 1/3 - (1/83:ℝ)/48 := by
  have h83 : (0:ℝ) < 1/83 := by norm_num
  have h12 : rounds h83 = 12 := rounds_eq_twelve
  refine ⟨threshold_one,fun t ht => ?_,fun t ht => ?_,h12 ▸ rounds_spec h83,fun t ht => ?_⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact threshold_succ t
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact threshold_closed t
  · by_contra! h
    exact absurd (rounds_le h83 h) (by omega)

/-- Section 3.3. In the cycle two thirds of the voters object to the committee `{A}` in favor of
`C`, and one third to `{A,B}`. -/
theorem committee_objections :
    (voters Condorcet.Label).law (Condorcet.profile.Objects {0} 2) = 2/3 ∧
    (voters Condorcet.Label).law (Condorcet.profile.Objects {0,1} 2) = 1/3 :=
  Condorcet.objections

/-- Section 3.5, equation (path). -/
theorem path_bounds {V C X : Type} [Fintype V] [Nonempty V] [MetricSpace X] {p : Profile V C}
    (x : Scene p X) {b c : C} (ht : 0 < p.share c b) :
    p.share c b * dist (x.z b) (x.z c) ≤ 2 * x.cost b ∧
      x.cost c ≤ (2/p.share c b - 1) * x.cost b := x.path ht le_rfl

/-- Section 4.1, equation (price), and its converse at the end of the section. Here
`Price.suffix p t v b` is the suffix minimum `h_v(b)` and `Price.drop p a t v` is the largest
drop `r_v`. -/
theorem price_test {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C} {a : C}
    {P : Lot C} {L : ℝ} (hL : 0 ≤ L) :
    (∀ (X : Type) [MetricSpace X] (x : Scene p X), P.E x.cost ≤ (1+2*L) * x.cost a) ↔
      ∀ t : C → ℝ, t a = 0 →
        (voters V).E (fun v => P.E (Price.suffix p t v)) ≤
          L * (voters V).E (Price.drop p a t) := price_criterion hL

/-- Section 4.1. With price one for every candidate except `a`, equation (price) is equation
(binary). -/
theorem unit_prices {V C : Type} [Fintype C] (p : Profile V C) (a : C) (v : V) :
    let t (c : C) := bit (c ≠ a)
    (∀ b, Price.suffix p t v b = bit (¬ p.pref v b a)) ∧
      Price.drop p a t v = bit (¬ ∀ c, p.pref v a c) := Voting.unit_prices p a v

/-- Section 4.1. The labels for the cycle, with `λ = 1/2` and the comparator `A`. They are a
certificate in the sense of Lemma 4. The definition of `Condorcet.cert` lists the labels as in
the paper. -/
theorem cycle_certificate :
    let frequency (f : Fin 3 × Fin 3 × Fin 3 → Fin 3) (j : Fin 3) :=
      (voters (Fin 3)).E fun v => (voters (Fin 3)).E fun b =>
        (Condorcet.cert v b).law fun z => f z = j
    (∀ v b z, 0 < (Condorcet.cert v b).w z →
      Condorcet.profile.pref v b z.1 ∧ Condorcet.profile.pref v z.2.1 z.2.2) ∧
    ∀ j, frequency (fun z => z.1) j + 1/2 * frequency (fun z => z.2.2) j =
      bit (0 = j) + 1/2 * frequency (fun z => z.2.1) j := Condorcet.certificate

/-- Section 4.2. Midpoints are unique for `1 < s < ∞`, but not for `s = 1` or for the
largest-coordinate distance. -/
theorem midpoints :
    (∀ (s : ℝ) (d : ℕ), 1 < s → ∀ a c u v : Space s d, dist u a = dist a c / 2 →
      dist u c = dist a c / 2 → dist v a = dist a c / 2 → dist v c = dist a c / 2 → u = v) ∧
    (∃ a c u v : Space 1 3, u ≠ v ∧ dist u a = dist a c / 2 ∧
      dist u c = dist a c / 2 ∧ dist v a = dist a c / 2 ∧ dist v c = dist a c / 2) ∧
    ∃ a c u v : Fin 2 → ℝ, a ≠ c ∧ u ≠ v ∧ dist u a = dist a c / 2 ∧
      dist u c = dist a c / 2 ∧ dist v a = dist a c / 2 ∧ dist v c = dist a c / 2 := by
  obtain ⟨h,⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩ := Condorcet.city_midpoints
  refine ⟨fun s d hs a c u v => Condorcet.lp_midpoint_unique hs,⟨Condorcet.cityScene.z 0,
    Condorcet.cityScene.z 2,Condorcet.cityScene.v 1,Condorcet.cityScene.v 2,fun h' => ?_,
    ?_,?_,?_,?_⟩,sup_midpoints⟩
  · have : Condorcet.d Condorcet.cityScene 1 1 = Condorcet.d Condorcet.cityScene 2 1 :=
      congrArg (dist · (Condorcet.cityScene.z 1)) h'
    linarith
  all_goals rw [h]
  · exact h1.trans (by norm_num)
  · exact h2.trans (by norm_num)
  · exact h3.trans (by norm_num)
  · exact h4.trans (by norm_num)

/-- Section 5.1 and Appendix C. A sequence of `q`-balanced profiles that is tight against `a` has
a limiting election, at the scale at which the largest distance `(e k).reach (a k)` of a candidate
to `a` is one. Limits are along an ultrafilter `U`. A sequence of candidates has the location
`place b`, and `event A` is the event that the voter is in `A k`. Distances, probabilities and
ballots pass to the limit. Lemmas 6 to 8 apply to `l`. The labels of the limit are built from
those of Lemma 4 along the sequence, and the fields of `Limit` are Facts 1, 3 and 4. -/
theorem limiting_election {s : ℝ} (hs : 1 < s) {e : ℕ → Election} (he : ∀ k, (e k).s = s)
    {a : Election.Comparators e} {L q : ℝ} (h : Election.Tight e a L) (hL : 1/2 < L)
    (hb : ∀ k, (e k).p.balanced q) :
    ∃ (U : Ultrafilter ℕ) (l : Limit) (place : Election.Comparators e → l.E)
      (event : (∀ k, Set (e k).V) → Set l.Ω),
      (U : Filter ℕ) ≤ atTop ∧ l.L = L ∧ l.q = q ∧ range place = l.K ∧ place a = 0 ∧
      (∀ b c, Tendsto (fun k => dist ((e k).x.z (b k)) ((e k).x.z (c k)) / (e k).reach (a k)) U
        (𝓝 ‖place b - place c‖)) ∧
      (∀ A, MeasurableSet (event A) ∧
        Tendsto (fun k => (voters (e k).V).law fun v => v ∈ A k) U (𝓝 (l.μ.real (event A)))) ∧
      (∀ A B, event (fun k => A k ∩ B k) = event A ∩ event B) ∧
      (∀ A, event (fun k => (A k)ᶜ) = (event A)ᶜ) ∧
      ∀ b c : Election.Comparators e, ∀ᵐ ω ∂l.μ,
        ω ∈ event (fun k => {v | (e k).p.pref v (b k) (c k)}) →
          ‖l.v ω - place b‖ ≤ ‖l.v ω - place c‖ :=
  h.exists_limit hs (fun k => by rw [he]; exact ⟨le_rfl,le_rfl⟩) hL hb

/-- Section 5.1 and Appendix C, without balance. Radii may be infinite. A candidate at `x` is
recorded at `x/(1+‖x‖)`, so `place b` has the direction of the candidate, and its norm is one if
the radius is infinite. The field `rays` of `RayLimit` is Fact 4. -/
theorem limiting_rays {s : ℝ} (hs : 1 < s) {e : ℕ → Election} (he : ∀ k, (e k).s = s)
    {a : Election.Comparators e} {L : ℝ} (h : Election.Tight e a L) (hL : 1/2 < L) :
    ∃ (U : Ultrafilter ℕ) (l : RayLimit) (place : Election.Comparators e → l.E)
      (event : (∀ k, Set (e k).V) → Set l.Ω),
      (U : Filter ℕ) ≤ atTop ∧ l.L = L ∧ place a = 0 ∧
      (∀ ω, l.S ω ∈ range place ∧ l.C ω ∈ range place ∧ l.F ω ∈ range place) ∧
      (∀ b, Tendsto (fun k => let ρ := Election.radius e a b k / 2; ρ / (1 + ρ)) U
        (𝓝 ‖place b‖)) ∧
      (∀ A, MeasurableSet (event A) ∧
        Tendsto (fun k => (voters (e k).V).law fun v => v ∈ A k) U (𝓝 (l.μ.real (event A)))) ∧
      (∀ A B, event (fun k => A k ∩ B k) = event A ∩ event B) ∧
      (∀ A, event (fun k => (A k)ᶜ) = (event A)ᶜ) ∧
      ∀ b c : Election.Comparators e, ‖place b‖ < 1 → ‖place c‖ < 1 → ∀ᵐ ω ∂l.μ,
        ω ∈ event (fun k => {v | (e k).p.pref v (b k) (c k)}) →
          ‖l.v ω - (1 - ‖place b‖)⁻¹ • place b‖ ≤ ‖l.v ω - (1 - ‖place c‖)⁻¹ • place c‖ :=
  h.exists_rays hs (fun k => by rw [he]; exact ⟨le_rfl,le_rfl⟩) hL

/-- Section 5.3. There are at most `1/q` locations of radius one. -/
theorem farthest_locations (l : Limit) (hq : 0 < l.q) :
    {u | u ∈ l.K ∧ ‖u‖ = 1}.Finite ∧ ({u | u ∈ l.K ∧ ‖u‖ = 1}.ncard : ℝ) ≤ 1/l.q :=
  l.top_count hq

/-- Section 6. The constant in Theorem 1 vanishes at both ends of the range. -/
theorem constant_vanishes {γ : ℝ → ℝ} (h0 : ∀ s, 1 < s → 0 < γ s)
    (h : ∀ s, 1 < s → DLpM s 3 ≤ DMetM 3 - γ s) :
    Tendsto γ atTop (𝓝 0) ∧ Tendsto γ (𝓝[>] 1) (𝓝 0) := gap_vanishes h0 h

/-- Section 6. The example in the Euclidean plane with the number in the proof of Theorem 3(b). -/
theorem planar_example : 2.00216 < 2 + (23:ℝ)/10633 ∧
    ∃ p : Profile (Fin 51) (Fin 3), ∀ (D : ℝ) (P : Lot (Fin 3)),
      (∀ (x : Scene p (Space 2 2)) a, P.E x.cost ≤ D * x.cost a) → 2 + 23/10633 ≤ D :=
  ⟨plane_number,plane_example⟩

/-- Section 6. For the largest-coordinate distance, which is the distance of `Fin d → ℝ`, there
is no gap for any profile and lottery. -/
theorem largest_coordinate {V C : Type} [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C)
    (P : Lot C) (D : ℝ) :
    (∀ (d : ℕ) (x : Scene p (Fin d → ℝ)) (a : C), P.E x.cost ≤ D * x.cost a) ↔ General D p P :=
  inSup_iff

/-- Section 7. The table of optima, and the reading of Theorem 4 in terms of `L_n`. -/
theorem size_table {n : ℕ} :
    (3 ≤ n → n ≤ 6 → DMetNM n 3 = 2) ∧ (7 ≤ n → 2 + 1/416 ≤ DMetNM n 3) ∧
    (∀ m, 3 ≤ n → 4 ≤ m → 2 + 1/416 ≤ DMetNM n m) ∧
    ∀ m, 0 < n → 2 ≤ m →
      ((3 ≤ n ∧ 3 ≤ m ∧ (n,m) ∉ ({(4,3),(6,3)} : Set (ℕ × ℕ))) ↔ binary n < DMetNM n m) := by
  refine ⟨Tri.small_value,fun h => compromise_metric h le_rfl,fun m hn hm => ?_,
    fun m => strict_iff_above⟩
  exact (by norm_num : (2:ℝ) + 1/416 ≤ 2 + 1/83).trans (large_metric (.inr ⟨hn,hm⟩))

/-- Section 7.2, equation (roottest). If `Φ(2) ≤ 0` the exact optimum is
`2 - Φ(2)/(ω·k)`, and it is at least `2 - Φ(2)/n`. For the seven ballots it is `2 + 1/83`. -/
theorem exact_optimum :
    (∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] (p : Profile V C),
      Fintype.card C = 3 → Tri.phi p 2 ≤ 0 →
        IsLeast {D | ∃ P, General D p P} (2 - Tri.phi p 2 / ∑ i, Tri.weight p i * Tri.miss p i) ∧
        2 - Tri.phi p 2 / Fintype.card V ≤
          2 - Tri.phi p 2 / ∑ i, Tri.weight p i * Tri.miss p i) ∧
    IsLeast {D | ∃ P, General D (Example.election 3 3 1) P} (2 + 1/83) := by
  refine ⟨fun V C _ _ _ _ p hc hz => ?_,Example.seven_optimal.1,fun d ⟨P,hP⟩ =>
    Example.seven_optimal.2 d P hP⟩
  obtain ⟨⟨h1,h2⟩,h3,_⟩ := Tri.root_test p hc hz
  exact ⟨⟨h1,fun d ⟨P,hP⟩ => h2 d P hP⟩,h3⟩

/-- Section 7.3. The family of profiles behind the bound `2 + 1/416`. -/
theorem compromise_family {n : ℕ} (hn : 7 ≤ n) :
    ∃ a b c : ℕ, a = n/7 ∧ a + 2*b + c = n ∧ 0 < a ∧ c ≤ 1 ∧ c ≤ a ∧ 3*a ≤ b ∧ n ≤ 13*a ∧
      ∃ (_ : Nonempty (Example.Person (b+c) b a)), ∀ (D : ℝ) (P : Lot Example.Label),
        General D (Example.election (b+c) b a) P → 2 + 1/416 ≤ D := Example.family n hn

/-- Section 8. For fixed numbers of voters and candidates a finite dimension suffices. -/
theorem dimension_suffices {s : ℝ} (hs : 1 ≤ s) {n m d : ℕ} (hd : (n+m)*(n+m-1)/2 ≤ d) :
    bySize s d n m = DLpNM s n m := finite_dimension hs hd

/-- Appendix E.1. Large exponents for fixed numbers of voters and candidates. -/
theorem large_exponents {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Tendsto (fun s => DLpNM s n m) atTop (𝓝 (DMetNM n m)) := large_sizes hn hm

/-- Appendix E.2. With three candidates every realization has a counterpart in `ℓ_1^3` with
the same distances from the voters to the candidates and between the candidates. -/
theorem city_block_realization {V C : Type} [Fintype C] {p : Profile V C}
    (hc : Fintype.card C = 3) {X : Type} [MetricSpace X] (x : Scene p X) :
    ∃ y : Scene p (Space 1 3), (∀ v c, dist (y.v v) (y.z c) = dist (x.v v) (x.z c)) ∧
      ∀ c c', dist (y.z c) (y.z c') = dist (x.z c) (x.z c') := city_block hc x

/-- Appendix F.1. Three to six voters. -/
theorem small_electorates {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 6) :
    DMetNM n 3 = 2 ∧ ∀ m, 4 ≤ m → 2 + 1/51 ≤ DMetNM n m :=
  ⟨Tri.small_value hn hn',fun _ hm => Cert.four_small hn hn' hm⟩

/-- Appendix F.2. The metric lower bound for larger electorates or more candidates. -/
theorem metric_lower_bound {n m : ℕ} (h : (7 ≤ n ∧ 3 ≤ m) ∨ (3 ≤ n ∧ 4 ≤ m)) :
    2 + 1/83 ≤ DMetNM n m := large_metric h

end Voting.Paper
