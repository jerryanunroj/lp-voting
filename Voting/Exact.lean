import Voting.Scope

/-! Sections 2.1 and 3.1. Optima for a given number of candidates and a condition on
the number of voters. Candidate copies transfer a guarantee from exactly `m` to at
most `m` candidates without changing the electorate. -/
noncomputable section
namespace Voting
namespace Copies
variable {V C B : Type} [Fintype B] (p : Profile V C) (f : B → C)
def index (b : B) := (Fintype.equivFin B b).val
def rank (i : V) (b : B) := p.rank i (f b) * Fintype.card B + index b

theorem order {i : V} {a b : B} (h : rank p f i a ≤ rank p f i b) :
    p.pref i (f a) (f b) := by
  unfold Profile.pref
  by_contra! hn
  have hc := Nat.mul_le_mul_right (Fintype.card B) (Nat.succ_le_of_lt hn)
  have hb : index b < Fintype.card B := (Fintype.equivFin B b).isLt
  rw [Nat.succ_mul] at hc
  unfold rank at h
  omega

/-- Candidate `b` is a copy of `f b`. The copies of a candidate are consecutive on
each ballot, in a fixed order. -/
def profile : Profile V B where
  rank := rank p f
  inj i a b he := by
    have hf := p.anti (order p f he.le) (order p f he.ge)
    unfold rank at he
    rw [hf] at he
    exact (Fintype.equivFin B).injective (Fin.ext (Nat.add_left_cancel he))

/-- The copies are placed at the location of the original candidate. -/
def extend {X : Type} [MetricSpace X] (x : Scene p X) : Scene (profile p f) X where
  v := x.v
  z b := x.z (f b)
  comp i _ _ h := x.comp i _ _ (order p f h)

variable [Fintype C] [Fintype V] [Nonempty V] {D : ℝ} {P : Lot B}

theorem general (hf : Function.Surjective f) (h : General D (profile p f) P) :
    General D p (P.push f) := by
  intro X _ x a
  obtain ⟨b,rfl⟩ := hf a
  rw [Lot.push_E]
  exact h X (extend p f x) b
theorem inLp {s : ℝ} (hf : Function.Surjective f) (h : InLp s D (profile p f) P) :
    InLp s D p (P.push f) := by
  intro d x a
  obtain ⟨b,rfl⟩ := hf a
  rw [Lot.push_E]
  exact h d (extend p f x) b
theorem across {I : Set ℝ} (hf : Function.Surjective f) (h : Across I D (profile p f) P) :
    Across I D p (P.push f) := fun s hs => inLp p f hf (h s hs)

omit [Fintype V] [Nonempty V] in
theorem padding [Nonempty C] {m : ℕ} (hm : Fintype.card C ≤ m) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B), Fintype.card B = m ∧
      ∃ f : B → C, Function.Surjective f := by
  let B := C ⊕ Fin (m - Fintype.card C)
  let f : B → C := Sum.elim id (fun _ => Classical.arbitrary C)
  exact ⟨B,inferInstance,inferInstance,by simp [B,Nat.add_sub_of_le hm],f,
    fun a => ⟨.inl a,rfl⟩⟩

end Copies

namespace Exact

/-- At most `m` candidates and an electorate whose size satisfies `U`. -/
def sizes (U : ℕ → Prop) (m : ℕ) : Scope :=
  ⟨fun n k => U n ∧ k ≤ m, fun h g => ⟨h.1,le_trans g h.2⟩⟩
/-- Every profile with exactly `m` candidates and an electorate whose size satisfies `U`
admits a lottery that guarantees `D` in all metric spaces. -/
def met (U : ℕ → Prop) (m : ℕ) (D : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), U (Fintype.card V) → Fintype.card C = m → ∃ P, General D p P
/-- The same in `ℓ_s`. -/
def lp (s : ℝ) (U : ℕ → Prop) (m : ℕ) (D : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), U (Fintype.card V) → Fintype.card C = m → ∃ P, InLp s D p P
/-- The same in `ℓ_s` with one lottery per profile for all `s ∈ I`. -/
def across (I : Set ℝ) (U : ℕ → Prop) (m : ℕ) (D : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), U (Fintype.card V) → Fintype.card C = m → ∃ P, Across I D p P

def dm (U : ℕ → Prop) (m : ℕ) := sInf {d : ℝ | met U m d}
def dl (s : ℝ) (U : ℕ → Prop) (m : ℕ) := sInf {d : ℝ | lp s U m d}
def da (I : Set ℝ) (U : ℕ → Prop) (m : ℕ) := sInf {d : ℝ | across I U m d}

variable {U : ℕ → Prop} {m : ℕ} {s D : ℝ} {I : Set ℝ}

theorem across_singleton : across {s} U m D ↔ lp s U m D := by
  simp only [across,lp,Across,Set.mem_singleton_iff,forall_eq]
theorem da_singleton : da {s} U m = dl s U m := by simp only [da,dl,across_singleton]

variable (U m)
theorem met_iff (D : ℝ) : met U m D ↔ (sizes U m).met D := by
  refine ⟨?_,fun h V C _ _ _ _ p hu hm => h V C p ⟨hu,hm.le⟩⟩
  intro h V C _ _ _ _ p hs
  obtain ⟨B,_,_,hb,f,hf⟩ := Copies.padding (C := C) (m := m) hs.2
  obtain ⟨P,hP⟩ := h V B (Copies.profile p f) hs.1 hb
  exact ⟨P.push f,Copies.general p f hf hP⟩
theorem across_iff (I : Set ℝ) (D : ℝ) : across I U m D ↔ (sizes U m).lp I D := by
  refine ⟨?_,fun h V C _ _ _ _ p hu hm => h V C p ⟨hu,hm.le⟩⟩
  intro h V C _ _ _ _ p hs
  obtain ⟨B,_,_,hb,f,hf⟩ := Copies.padding (C := C) (m := m) hs.2
  obtain ⟨P,hP⟩ := h V B (Copies.profile p f) hs.1 hb
  exact ⟨P.push f,Copies.across p f hf hP⟩
theorem lp_iff (s D : ℝ) : lp s U m D ↔ (sizes U m).lp {s} D :=
  across_singleton.symm.trans (across_iff U m {s} D)

theorem dm_eq : dm U m = (sizes U m).dm := by simp only [dm,Scope.dm,met_iff]
theorem da_eq (I : Set ℝ) : da I U m = (sizes U m).dl I := by
  simp only [da,Scope.dl,across_iff]
theorem dl_eq (s : ℝ) : dl s U m = (sizes U m).dl {s} := by rw [← da_singleton,da_eq]

variable {U m}
theorem met.mono {H : ℝ} (h : met U m D) (hd : D ≤ H) : met U m H :=
  (met_iff _ _ _).mpr (((met_iff _ _ _).mp h).mono hd)
theorem across.mono {H : ℝ} (h : across I U m D) (hd : D ≤ H) : across I U m H :=
  (across_iff _ _ _ _).mpr (((across_iff _ _ _ _).mp h).mono hd)
theorem lp.mono {H : ℝ} (h : lp s U m D) (hd : D ≤ H) : lp s U m H :=
  across_singleton.mp ((across_singleton.mpr h).mono hd)

/-- A guarantee for exactly `m` candidates holds for fewer candidates. -/
theorem met.fewer {k : ℕ} (h : met U m D) (hk : k ≤ m) : met U k D :=
  fun V C _ _ _ _ p hu hc => (met_iff _ _ _).mp h V C p ⟨hu,hc.le.trans hk⟩
theorem across.fewer {k : ℕ} (h : across I U m D) (hk : k ≤ m) : across I U k D :=
  fun V C _ _ _ _ p hu hc => (across_iff _ _ _ _).mp h V C p ⟨hu,hc.le.trans hk⟩
theorem lp.fewer {k : ℕ} (h : lp s U m D) (hk : k ≤ m) : lp s U k D :=
  across_singleton.mp ((across_singleton.mpr h).fewer hk)

theorem met.across (h : met U m D) (I : Set ℝ) : across I U m D := by
  intro V C _ _ _ _ p hu hc
  obtain ⟨P,hP⟩ := h V C p hu hc
  exact ⟨P,hP.across I⟩
theorem met.lp (h : met U m D) (s : ℝ) : lp s U m D := across_singleton.mp (h.across {s})
theorem across.lp (h : across I U m D) (hs : s ∈ I) : lp s U m D := by
  intro V C _ _ _ _ p hu hc
  obtain ⟨P,hP⟩ := h V C p hu hc
  exact ⟨P,hP s hs⟩

end Exact

/-- `D_Met(n,m)`, the metric optimum for `n` voters and `m` candidates. -/
def DMetNM (n m : ℕ) := Exact.dm (fun i => i = n) m
/-- `D_s(n,m)`, the optimum in `ℓ_s` for `n` voters and `m` candidates. -/
def DLpNM (s : ℝ) (n m : ℕ) := Exact.dl s (fun i => i = n) m
/-- The optimum for `n` voters and `m` candidates if one rule serves all `s ∈ I`. -/
def DAcrossNM (I : Set ℝ) (n m : ℕ) := Exact.da I (fun i => i = n) m
/-- `D_Met(m)`, the metric optimum for `m` candidates and any number of voters. -/
def DMetM (m : ℕ) := Exact.dm (fun _ => True) m
/-- `D_s(m)`, the optimum in `ℓ_s` for `m` candidates and any number of voters. -/
def DLpM (s : ℝ) (m : ℕ) := Exact.dl s (fun _ => True) m
/-- The optimum for `m` candidates if one rule serves all `s ∈ I`. -/
def DAcrossM (I : Set ℝ) (m : ℕ) := Exact.da I (fun _ => True) m

namespace Scope
variable (S : Scope)

theorem feasible : {d : ℝ | S.met d}.Nonempty :=
  ⟨3,fun V C _ _ _ _ p _ => metric_three V C p⟩

/-- Every number above the optimum is a guarantee. -/
theorem above_inf {Y : ℝ} (h : S.dm < Y) : S.met Y := by
  obtain ⟨D,hd,hD⟩ := exists_lt_of_csInf_lt S.feasible h
  exact (show S.met D from hd).mono hD.le

theorem at_most_three : S.dm ≤ 3 := by
  by_cases hb : BddBelow {d : ℝ | S.met d}
  · exact csInf_le hb (show S.met 3 from fun V C _ _ _ _ p _ => metric_three V C p)
  · unfold dm
    rw [Real.sInf_of_not_bddBelow hb]
    norm_num

theorem dl_le {I : Set ℝ} {H : ℝ} (hh : 0 ≤ H) (h : S.lp I H) : S.dl I ≤ H := by
  by_cases hb : BddBelow {d : ℝ | S.lp I d}
  · exact csInf_le hb h
  · unfold dl
    rwa [Real.sInf_of_not_bddBelow hb]

end Scope
end Voting
