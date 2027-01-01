import Voting.SizeTools
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! Sections 3.1 and 6. The optima are nondecreasing in the number of candidates, and
the unrestricted optimum is their supremum and their limit. The optimum for `m`
candidates is also the supremum over the numbers of voters. -/
noncomputable section
open Filter Topology Set
namespace Voting

/-- A family of upward closed sets of guarantees. The optimum for all members at once is the
least upper bound of the optima. -/
theorem family_sup {ι : Type} (T : Set ι) (B : ι → ℝ → Prop) (hT : T.Nonempty)
    (hb : ∀ i ∈ T, ∀ d, B i d → 1 ≤ d) (hf : ∀ i ∈ T, B i 3)
    (hd : ∀ i ∈ T, ∀ d r, d ≤ r → B i d → B i r) :
    IsLUB ((fun i => sInf {d | B i d}) '' T) (sInf {d | ∀ i ∈ T, B i d}) := by
  have h1 (i) (h : i ∈ T) : BddBelow {d | B i d} := ⟨1,hb i h⟩
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    exact le_csInf ⟨3,hf⟩ fun d h => csInf_le (h1 i hi) (h i hi)
  · intro b hb'
    refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
    obtain ⟨j,hj⟩ := hT
    refine csInf_le ⟨1,fun d h => hb j hj d (h j hj)⟩ fun i hi => ?_
    obtain ⟨d,h,hdr⟩ := exists_lt_of_csInf_lt ⟨3,hf i hi⟩ ((hb' ⟨i,hi,rfl⟩).trans_lt hr)
    exact hd i hi d r hdr.le h

/-- For a nested family indexed by the number of candidates the supremum is a limit. -/
theorem size_limit (B : ℕ → ℝ → Prop) (H : ℝ → Prop)
    (hb : ∀ m, 0 < m → ∀ d, B m d → 1 ≤ d) (hf : ∀ m, B m 3)
    (he : ∀ d, H d ↔ ∀ m, 0 < m → B m d)
    (hm : ∀ m k, m ≤ k → ∀ d, B k d → B m d)
    (hd : ∀ m d r, d ≤ r → B m d → B m r) :
    let v := fun m => sInf {d | B m d}
    MonotoneOn v (Ici 1) ∧ IsLUB (v '' Ici 1) (sInf {d | H d}) ∧
      Tendsto v atTop (𝓝 (sInf {d | H d})) := by
  intro v
  have mono : MonotoneOn v (Ici 1) := fun m mp k _ h =>
    le_csInf ⟨3,hf k⟩ fun d g => csInf_le ⟨1,hb m mp⟩ (hm m k h d g)
  have lub : IsLUB (v '' Ici 1) (sInf {d | H d}) := by
    have h := family_sup (Ici 1) B ⟨1,mem_Ici.mpr le_rfl⟩ hb (fun m _ => hf m)
      (fun m _ => hd m)
    have e : {d | ∀ m ∈ Ici 1, B m d} = {d | H d} := by ext d; exact (he d).symm
    rwa [e] at h
  refine ⟨mono,lub,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨_,⟨k,hk,rfl⟩,h,_⟩ := lub.exists_between ha
    exact (eventually_ge_atTop k).mono fun m hkm =>
      h.trans_le (mono hk ((show 1 ≤ k from hk).trans hkm) hkm)
  · intro b hb'
    exact (eventually_ge_atTop 1).mono fun k hp => (lub.1 ⟨k,hp,rfl⟩).trans_lt hb'

/-- Section 3.1 for the metric optimum. -/
theorem met_candidate_limit :
    MonotoneOn DMetM (Ici 1) ∧ IsLUB (DMetM '' Ici 1) DMet ∧ Tendsto DMetM atTop (𝓝 DMet) :=
  size_limit (Exact.met (fun _ => True)) MetricBound
    (fun _ hm _ h => Exact.met.one (n := 1) trivial one_pos hm h) (Exact.three _)
    (fun _ => ⟨fun h _ _ V C _ _ _ _ p _ _ => h V C p,
      fun h V C _ _ _ _ p => h _ Fintype.card_pos V C p trivial rfl⟩)
    (fun _ _ h _ g => g.fewer h) (fun _ _ _ h g => g.mono h)

/-- Section 3.1 for one rule serving all exponents in `I`. -/
theorem across_candidate_limit {I : Set ℝ} (hI : I.Nonempty) :
    MonotoneOn (DAcrossM I) (Ici 1) ∧ IsLUB (DAcrossM I '' Ici 1) (Scope.full.dl I) ∧
      Tendsto (DAcrossM I) atTop (𝓝 (Scope.full.dl I)) :=
  size_limit (Exact.across I (fun _ => True)) (Scope.full.lp I)
    (fun _ hm _ h => Exact.across.one (n := 1) trivial one_pos hm hI h)
    (fun m => (Exact.three _ m).across I)
    (fun _ => ⟨fun h _ _ V C _ _ _ _ p _ _ => h V C p trivial,
      fun h V C _ _ _ _ p _ => h _ Fintype.card_pos V C p trivial rfl⟩)
    (fun _ _ h _ g => g.fewer h) (fun _ _ _ h g => g.mono h)

/-- Section 3.1 for the optimum in `ℓ_s`. -/
theorem lp_candidate_limit (s : ℝ) :
    MonotoneOn (DLpM s) (Ici 1) ∧ IsLUB (DLpM s '' Ici 1) (DLp s) ∧
      Tendsto (DLpM s) atTop (𝓝 (DLp s)) := by
  have h := across_candidate_limit (Set.singleton_nonempty s)
  have e : DAcrossM {s} = DLpM s := funext fun _ => Exact.da_singleton
  rwa [Scope.dl_full,e] at h

theorem gap_limit (s : ℝ) :
    Tendsto (fun m => DMetM m - DLpM s m) atTop (𝓝 (DMet - DLp s)) :=
  met_candidate_limit.2.2.sub (lp_candidate_limit s).2.2

theorem DMetM_le {m : ℕ} (hm : 0 < m) : DMetM m ≤ DMet := met_candidate_limit.2.1.1 ⟨m,hm,rfl⟩
theorem DLpM_le (s : ℝ) {m : ℕ} (hm : 0 < m) : DLpM s m ≤ DLp s :=
  (lp_candidate_limit s).2.1.1 ⟨m,hm,rfl⟩

variable {m : ℕ} (hm : 0 < m)
include hm

/-- For `m` candidates the metric optimum is the supremum over the numbers of voters. -/
theorem met_voter_sup : IsLUB ((fun n => DMetNM n m) '' Ici 1) (DMetM m) := by
  have h := family_sup (Ici 1) (fun n => Exact.met (fun i => i=n) m) ⟨1,mem_Ici.mpr le_rfl⟩
    (fun n hn _ h => Exact.met.one (U := fun i => i=n) rfl hn hm h) (fun _ _ => Exact.three _ m)
    (fun _ _ _ _ h g => g.mono h)
  have e : {d | ∀ n ∈ Ici 1, Exact.met (fun i => i=n) m d} =
      {d | Exact.met (fun _ => True) m d} := by
    ext d
    exact ⟨fun h V C _ _ _ _ p _ => h _ Fintype.card_pos V C p rfl,
      fun h n _ V C _ _ _ _ p _ => h V C p trivial⟩
  rwa [e] at h

/-- For `m` candidates the optimum in `ℓ_s` is the supremum over the numbers of voters. -/
theorem lp_voter_sup (s : ℝ) : IsLUB ((fun n => DLpNM s n m) '' Ici 1) (DLpM s m) := by
  have h := family_sup (Ici 1) (fun n => Exact.lp s (fun i => i=n) m) ⟨1,mem_Ici.mpr le_rfl⟩
    (fun n hn _ h => Exact.lp.one (U := fun i => i=n) rfl hn hm h)
    (fun _ _ => (Exact.three _ m).lp s)
    (fun _ _ _ _ h g => g.mono h)
  have e : {d | ∀ n ∈ Ici 1, Exact.lp s (fun i => i=n) m d} =
      {d | Exact.lp s (fun _ => True) m d} := by
    ext d
    exact ⟨fun h V C _ _ _ _ p _ => h _ Fintype.card_pos V C p rfl,
      fun h n _ V C _ _ _ _ p _ => h V C p trivial⟩
  rwa [e] at h

theorem DMetNM_le {n : ℕ} (hn : 0 < n) : DMetNM n m ≤ DMetM m :=
  (met_voter_sup hm).1 ⟨n,hn,rfl⟩
theorem DLpNM_le (s : ℝ) {n : ℕ} (hn : 0 < n) : DLpNM s n m ≤ DLpM s m :=
  (lp_voter_sup hm s).1 ⟨n,hn,rfl⟩

end Voting
