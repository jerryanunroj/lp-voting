import Voting.Norms
import Voting.Endpoints
import Voting.Strict
import Voting.CandidateLimits
import Voting.PlaneExample

/-! Theorem 3. Comparing norms (Section 6 and Appendix E). -/
noncomputable section
open Filter Topology Set
namespace Voting

/-! ### Part (a) -/

namespace Exact
variable {U : ℕ → Prop} {n m : ℕ} (hu : U n) (hn : 0 < n) (hm : 0 < m)
include hu hn hm

theorem dl_antitone {s r : ℝ} (hs : 1 ≤ s) (hr : s ≤ r) (h2 : r ≤ 2) : dl r U m ≤ dl s U m :=
  le_dl fun _ h => dl_le hu hn hm fun V C _ _ _ _ p hv hc =>
    (h V C p hv hc).imp fun _ hP => hP.up hs hr h2
theorem dl_two_le {s : ℝ} (hs : 1 ≤ s) : dl 2 U m ≤ dl s U m :=
  le_dl fun _ h => dl_le hu hn hm fun V C _ _ _ _ p hv hc =>
    (h V C p hv hc).imp fun _ hP => hP.two hs
end Exact

/-- Theorem 3(a), first part. -/
theorem norms_antitone {m : ℕ} (hm : 0 < m) {s r : ℝ} (hs : 1 ≤ s) (hr : s ≤ r) (h2 : r ≤ 2) :
    DLpM r m ≤ DLpM s m := Exact.dl_antitone (n := 1) trivial one_pos hm hs hr h2
/-- Theorem 3(a), second part. -/
theorem norms_two {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 1 ≤ s) : DLpM 2 m ≤ DLpM s m :=
  Exact.dl_two_le (n := 1) trivial one_pos hm hs

/-! ### Part (b) -/

theorem two_three : (2:ℝ) + 23/10633 ≤ DLpNM 2 51 3 := by
  obtain ⟨p,hp⟩ := plane_example
  refine Exact.le_dl fun d h => ?_
  obtain ⟨P,hP⟩ := h _ _ p (Fintype.card_fin _) (Fintype.card_fin _)
  exact hp d P (hP 2)

/-- Theorem 3(b) with the exact number from the proof. -/
theorem norms_lower {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs : 1 ≤ s) : 2 + 23/10633 ≤ DLpM s m :=
  calc _ ≤ DLpNM 2 51 3 := two_three
    _ ≤ DLpM 2 3 := DLpNM_le (by norm_num) 2 (by norm_num)
    _ ≤ DLpM 2 m := Exact.dl_mono (n := 1) trivial one_pos (by norm_num) hm
    _ ≤ DLpM s m := norms_two (by omega) hs
theorem norms_lower_all {s : ℝ} (hs : 1 ≤ s) : 2 + 23/10633 ≤ DLp s :=
  (norms_lower le_rfl hs).trans (DLpM_le s (by norm_num))

/-! ### Part (c) -/

theorem Scene.strict.sharp {V C X : Type} [MetricSpace X] {p : Profile V C} {x : Scene p X}
    (h : x.strict) : x.Sharp := h.2

/-- If strict realizations are limits of realizations in `ℓ_s` along `l`, the optimum in `ℓ_s`
converges to the metric optimum. The class of elections has any condition `U` on the number of
voters. -/
theorem Exact.tendsto_dl {U : ℕ → Prop} {n m : ℕ} (hu : U n) (hn : 0 < n) (hm : 0 < m)
    {l : Filter ℝ}
    (h : ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C),
      Fintype.card C = m → ∀ (X : Type) [MetricSpace X] (x : Scene p X), x.Sharp → x.Near l) :
    Tendsto (fun s => Exact.dl s U m) l (𝓝 (Exact.dm U m)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => .of_forall fun s =>
    (Exact.dl_le_dm hu hn hm s).trans_lt hb⟩
  obtain ⟨D,h1,h2⟩ := exists_between ha
  have hno : ¬ Exact.met U m D := fun hh => (Exact.dm_le hu hn hm hh).not_gt h2
  unfold Exact.met at hno
  push Not at hno
  obtain ⟨V,C,_,_,_,_,p,hv,hc,hP⟩ := hno
  have he := eventually_no_guarantee (l := l) (p := p) (D := D)
    (fun P hs => (general_iff_strict D P).mpr fun X _ x hx a => hs X x hx.sharp a)
    (fun X _ x hx => h V C p hc X x hx) (by push Not; exact hP)
  filter_upwards [he] with s hs
  refine h1.trans_le (Exact.le_dl fun d hd => ?_)
  by_contra! hlt
  obtain ⟨P,hP⟩ := hd V C p hv hc
  exact hs ⟨P,hP.mono hlt.le⟩

/-- Appendix E.1 for fixed numbers of voters and candidates. -/
theorem large_sizes {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Tendsto (fun s => DLpNM s n m) atTop (𝓝 (DMetNM n m)) :=
  Exact.tendsto_dl (U := fun i => i=n) rfl hn hm fun _ _ _ _ _ _ _ _ _ _ hx => hx.large
/-- Theorem 3(c), large exponents. -/
theorem large_candidates {m : ℕ} (hm : 0 < m) :
    Tendsto (fun s => DLpM s m) atTop (𝓝 (DMetM m)) :=
  Exact.tendsto_dl (n := 1) trivial one_pos hm fun _ _ _ _ _ _ _ _ _ _ hx => hx.large

theorem DLp_le_DMet (s : ℝ) : DLp s ≤ DMet :=
  le_csInf ⟨3,metric_three⟩ fun D h => by
    refine csInf_le ⟨1,fun d hd => ?_⟩ fun V C _ _ _ _ p => (h V C p).imp fun _ hP => hP.inLp s
    obtain ⟨_,_,⟨p⟩⟩ := exists_profile (n := 1) (m := 1) one_pos one_pos
    obtain ⟨P,hP⟩ := hd _ _ p
    exact hP.one

theorem large_all : Tendsto DLp atTop (𝓝 DMet) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => .of_forall fun s =>
    (DLp_le_DMet s).trans_lt hb⟩
  obtain ⟨m,hm,hm'⟩ := ((met_candidate_limit.2.2.eventually (lt_mem_nhds ha)).and
    (eventually_gt_atTop 0)).exists
  filter_upwards [(large_candidates hm').eventually (lt_mem_nhds hm)] with s hs
  exact hs.trans_le (DLpM_le s hm')

/-- Theorem 3(c), the city-block distance with three candidates. -/
theorem one_three : DLpM 1 3 = DMetM 3 :=
  le_antisymm (Exact.dl_le_dm (n := 1) trivial one_pos (by norm_num) 1)
    (Exact.le_dl fun _ h => Exact.dm_le (n := 1) trivial one_pos (by norm_num)
      fun V C _ _ _ _ p hv hc => (h V C p hv hc).imp fun _ hP => hP.city hc)

/-- Theorem 3(c), exponents tending to one. -/
theorem near_one_three : Tendsto (fun s => DLpM s 3) (𝓝[>] 1) (𝓝 (DMetM 3)) :=
  (Exact.tendsto_dl (n := 1) trivial one_pos (by norm_num) (l := 𝓝[≥] 1)
    fun _ _ _ _ _ _ hc _ _ _ hx => hx.near_one hc).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-! ### The largest-coordinate distance

At `p = ∞` there is no gap. `Fin d → ℝ` has this distance in Mathlib. -/

/-- A guarantee for the largest-coordinate distance in all dimensions. -/
def InSup (D : ℝ) {V C : Type} [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C)
    (P : Lot C) := ∀ (d : ℕ) (x : Scene p (Fin d → ℝ)) (a : C), P.E x.cost ≤ D * x.cost a

theorem inSup_iff {V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C}
    {P : Lot C} {D : ℝ} : InSup D p P ↔ General D p P := by
  refine ⟨fun h X _ x a => ?_,fun h _ x a => h _ x a⟩
  let e := (Fintype.equivFin (V ⊕ C)).symm
  let q : V ⊕ C → X := Sum.elim x.v x.z
  let F (i : V ⊕ C) : Fin (Fintype.card (V ⊕ C)) → ℝ := fun k => dist (q i) (q (e k))
  have hF (i j) : dist (F i) (F j) = dist (q i) (q j) := by
    apply le_antisymm
    · exact (dist_pi_le_iff dist_nonneg).mpr fun k => by
        rw [Real.dist_eq]; exact abs_dist_sub_le _ _ _
    · have := dist_le_pi_dist (F i) (F j) (e.symm j)
      simpa [F,Real.dist_eq] using this
  let y : Scene p (Fin (Fintype.card (V ⊕ C)) → ℝ) := ⟨fun v => F (.inl v),fun c => F (.inr c),
    fun i b c hbc => by rw [hF,hF]; exact x.comp i b c hbc⟩
  have hc : y.cost = x.cost := funext fun c => Lot.congr _ fun v => hF _ _
  simpa only [hc] using h _ y a

end Voting
