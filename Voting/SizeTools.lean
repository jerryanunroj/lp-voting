import Voting.Exact

/-! Total costs, and tools for the optima at exact election sizes. -/
noncomputable section
namespace Voting
open Finset

variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
theorem voters_sum (f : V → ℝ) :
    (Fintype.card V : ℝ) * (voters V).E f = ∑ i, f i := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [Lot.E,voters,← Finset.mul_sum,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

omit [Fintype C] in
theorem cost_sum {X : Type} [MetricSpace X] {p : Profile V C} (x : Scene p X) (a : C) :
    (Fintype.card V : ℝ) * x.cost a = ∑ i, dist (x.v i) (x.z a) := voters_sum _

/-- No lottery guarantees less than one, even on the line. -/
theorem InLp.one [Nonempty C] {p : Profile V C} {P : Lot C} {s D : ℝ}
    (h : InLp s D p P) : 1 ≤ D := by
  let e : Fin 1 → ℝ → Space s 1 := fun i a => PiLp.single (expo s) i a
  let x : Scene p (Space s 1) := ⟨fun _ => e 0 0,fun _ => e 0 1,fun _ _ _ _ => le_rfl⟩
  have hd : dist (e 0 0) (e 0 1) = 1 := by
    simp only [e,Space.line_dist]; norm_num
  have hc (b : C) : x.cost b = 1 := by simp [Scene.cost,x,hd]
  have he := h 1 x (Classical.arbitrary C)
  rwa [P.congr hc,Lot.const,hc,mul_one] at he

theorem Across.one [Nonempty C] {p : Profile V C} {P : Lot C} {I : Set ℝ} {D : ℝ}
    (hI : I.Nonempty) (h : Across I D p P) : 1 ≤ D := (h _ hI.some_mem).one
theorem General.one [Nonempty C] {p : Profile V C} {P : Lot C} {D : ℝ}
    (h : General D p P) : 1 ≤ D := (h.inLp 1).one

/-- A profile with `n` voters and `m` candidates. -/
theorem exists_profile {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ (_ : Nonempty (Fin n)) (_ : Nonempty (Fin m)), Nonempty (Profile (Fin n) (Fin m)) :=
  ⟨⟨⟨0,hn⟩⟩,⟨⟨0,hm⟩⟩,⟨⟨fun _ i => i.val,fun _ => Fin.val_injective⟩⟩⟩

namespace Exact
variable {U : ℕ → Prop} {n m : ℕ} {s D : ℝ} {I : Set ℝ}

theorem three (U : ℕ → Prop) (m : ℕ) : met U m 3 :=
  fun V C _ _ _ _ p _ _ => metric_three V C p

variable (hu : U n) (hn : 0 < n) (hm : 0 < m)
include hu hn hm

theorem lp.one (h : lp s U m D) : 1 ≤ D := by
  obtain ⟨_,_,⟨p⟩⟩ := exists_profile hn hm
  obtain ⟨_,hP⟩ := h _ _ p (by rwa [Fintype.card_fin]) (Fintype.card_fin _)
  exact hP.one
theorem across.one (hI : I.Nonempty) (h : across I U m D) : 1 ≤ D :=
  (h.lp hI.some_mem).one hu hn hm
theorem met.one (h : met U m D) : 1 ≤ D := (h.lp 1).one hu hn hm

theorem dm_le (h : met U m D) : dm U m ≤ D := csInf_le ⟨1,fun _ g => met.one hu hn hm g⟩ h
theorem dl_le (h : lp s U m D) : dl s U m ≤ D :=
  csInf_le ⟨1,fun _ g => lp.one hu hn hm g⟩ h
theorem da_le (hI : I.Nonempty) (h : across I U m D) : da I U m ≤ D :=
  csInf_le ⟨1,fun _ g => across.one hu hn hm hI g⟩ h

omit hu hn hm in
theorem le_dm (h : ∀ d, met U m d → D ≤ d) : D ≤ dm U m := le_csInf ⟨3,three U m⟩ h
omit hu hn hm in
theorem le_dl (h : ∀ d, lp s U m d → D ≤ d) : D ≤ dl s U m :=
  le_csInf ⟨3,(three U m).lp s⟩ h
omit hu hn hm in
theorem le_da (h : ∀ d, across I U m d → D ≤ d) : D ≤ da I U m :=
  le_csInf ⟨3,(three U m).across I⟩ h

theorem da_le_dm (hI : I.Nonempty) : da I U m ≤ dm U m :=
  le_dm fun _ h => da_le hu hn hm hI (h.across I)
theorem dl_le_dm (s : ℝ) : dl s U m ≤ dm U m := le_dm fun _ h => dl_le hu hn hm (h.lp s)
theorem dl_le_da (hs : s ∈ I) : dl s U m ≤ da I U m :=
  le_da fun _ h => dl_le hu hn hm (h.lp hs)

omit hm in
/-- Section 3.1. The metric optimum is nondecreasing in the number of candidates. -/
theorem dm_mono {k : ℕ} (hk : 0 < k) (h : k ≤ m) : dm U k ≤ dm U m :=
  le_dm fun _ g => dm_le hu hn hk (g.fewer h)
omit hm in
/-- Section 3.1. The optimum in `ℓ_s` is nondecreasing in the number of candidates. -/
theorem dl_mono {k : ℕ} (hk : 0 < k) (h : k ≤ m) : dl s U k ≤ dl s U m :=
  le_dl fun _ g => dl_le hu hn hk (g.fewer h)
omit hm in
theorem da_mono {k : ℕ} (hI : I.Nonempty) (hk : 0 < k) (h : k ≤ m) : da I U k ≤ da I U m :=
  le_da fun _ g => da_le hu hn hk hI (g.fewer h)

end Exact

namespace NM
variable {n m : ℕ} {s D : ℝ}
abbrev Met (n m : ℕ) := Exact.met (fun i => i=n) m
abbrev Lp (s : ℝ) (n m : ℕ) := Exact.lp s (fun i => i=n) m

theorem three (n m : ℕ) : Met n m 3 := Exact.three _ m
theorem forget (h : Met n m D) : Lp s n m D := h.lp s

theorem dl_le (hn : 0 < n) (hm : 0 < m) (h : Lp s n m D) : DLpNM s n m ≤ D :=
  Exact.dl_le (U := fun i => i=n) rfl hn hm h
theorem dm_le (hn : 0 < n) (hm : 0 < m) (h : Met n m D) : DMetNM n m ≤ D :=
  Exact.dm_le (U := fun i => i=n) rfl hn hm h
theorem le_dl (h : ∀ d, Lp s n m d → D ≤ d) : D ≤ DLpNM s n m := Exact.le_dl h
theorem le_dm (h : ∀ d, Met n m d → D ≤ d) : D ≤ DMetNM n m := Exact.le_dm h

/-- Restricting the class of metric spaces cannot increase the optimum. -/
theorem comparison (s : ℝ) (hn : 0 < n) (hm : 0 < m) : DLpNM s n m ≤ DMetNM n m :=
  Exact.dl_le_dm (U := fun i => i=n) rfl hn hm s
theorem exact_value (s : ℝ) (hn : 0 < n) (hm : 0 < m) (hu : Met n m D) (hl : D ≤ DLpNM s n m) :
    DLpNM s n m = D ∧ DMetNM n m = D := by
  have h1 := comparison s hn hm
  have h2 := dm_le hn hm hu
  exact ⟨le_antisymm (h1.trans h2) hl,le_antisymm h2 (hl.trans h1)⟩
theorem sub {k : ℕ} (hk : k ≤ m) (h : Met n m D) : Met n k D := h.fewer hk
theorem sub_lp {k : ℕ} (hk : k ≤ m) (h : Lp s n m D) : Lp s n k D := h.fewer hk

theorem dm_mono {k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : k ≤ m) : DMetNM n k ≤ DMetNM n m :=
  Exact.dm_mono (U := fun i => i=n) rfl hn hk h
theorem dl_mono {k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : k ≤ m) : DLpNM s n k ≤ DLpNM s n m :=
  Exact.dl_mono (U := fun i => i=n) rfl hn hk h

omit [Nonempty V] in
private theorem relabel {k : ℕ} (hm : Fintype.card C = k) :
    ∃ f : Fin k → C, Function.Surjective f :=
  ⟨_,(Fintype.equivFinOfCardEq hm).symm.surjective⟩

theorem lp_from_fin {k : ℕ} {p : Profile V C} (hm : Fintype.card C = k) {d : ℝ}
    (h : ∀ r : Profile V (Fin k), ∃ P, InLp s d r P) : ∃ P, InLp s d p P := by
  obtain ⟨f,hf⟩ := relabel hm
  obtain ⟨P,hP⟩ := h (Copies.profile p f)
  exact ⟨P.push f,Copies.inLp p f hf hP⟩

theorem met_from_fin {k : ℕ} {p : Profile V C} (hm : Fintype.card C = k) {d : ℝ}
    (h : ∀ r : Profile V (Fin k), ∃ P, General d r P) : ∃ P, General d p P := by
  obtain ⟨f,hf⟩ := relabel hm
  obtain ⟨P,hP⟩ := h (Copies.profile p f)
  exact ⟨P.push f,Copies.general p f hf hP⟩

end NM
end Voting
