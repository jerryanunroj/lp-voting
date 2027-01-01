import Voting.SizeTools
import Voting.Strict

/-! Section 2.1. Only the order relations are available to the rule.
Gaps in the natural numbers used to encode a ranking have no effect.
The total-cost and cheapest-candidate formulations agree with the
mean-cost comparator inequalities, including at zero cost. -/
noncomputable section
open Finset
namespace Voting
variable {V C X : Type} [Fintype V] [Nonempty V] [Fintype C] [MetricSpace X]
    {p r : Profile V C} {D : ℝ} {P : Lot C}
namespace Scene
variable (x : Scene p X)

def total (a : C) := ∑ i, dist (x.v i) (x.z a)

theorem total_iff (P : Lot C) (D : ℝ) (a : C) :
    P.E x.total ≤ D * x.total a ↔ P.E x.cost ≤ D * x.cost a := by
  have hn : (0:ℝ) < Fintype.card V := by positivity
  have he : x.total = fun c => (Fintype.card V:ℝ) * x.cost c :=
    funext fun c => (cost_sum x c).symm
  rw [he,Lot.mul,mul_left_comm D,mul_le_mul_iff_right₀ hn]

theorem cheapest_iff [Nonempty C] (P : Lot C) (hD : 0 ≤ D) :
    (∀ b, P.E x.cost ≤ D * x.cost b) ↔
    ∃ a, (∀ b, x.total a ≤ x.total b) ∧ P.E x.total ≤ D*x.total a := by
  have hn : (0:ℝ) < Fintype.card V := by positivity
  constructor
  · intro h
    obtain ⟨a,ha⟩ := x.take_best
    refine ⟨a,fun b => ?_,(x.total_iff P D a).mpr (h a)⟩
    rw [total,total,← cost_sum,← cost_sum]
    exact mul_le_mul_of_nonneg_left (ha b) hn.le
  · rintro ⟨a,ha,h⟩ b
    exact (x.total_iff P D b).mp (h.trans (mul_le_mul_of_nonneg_left (ha b) hD))

theorem zero_iff (P : Lot C) (D : ℝ) {a : C} (ha : x.cost a = 0) :
    P.E x.total ≤ D * x.total a ↔ P.E x.cost = 0 := by
  rw [x.total_iff,ha,mul_zero]
  exact ⟨fun h => le_antisymm h (P.ge x.nn),fun h => h.le⟩

/-- Read the identical positions under a different numeric encoding. -/
def report (h : p.pref = r.pref) : Scene r X :=
  ⟨x.v,x.z,fun i b c hc => x.comp i b c (by rwa [h])⟩

omit [Fintype V] [Nonempty V] [Fintype C] in
theorem strict_report (h : p.pref = r.pref) (hx : x.strict) : (x.report h).strict :=
  ⟨hx.1,fun i b c he hc => hx.2 i b c he (by rwa [h])⟩

end Scene

/-- A rule receives labels and the binary comparisons on the ballots.
It may be assigned any value on an array that does not encode orders. -/
abbrev OrdinalRule : Type 1 := ∀ (V C : Type) [Fintype V] [Nonempty V]
  [Fintype C] [Nonempty C], (V → C → C → Prop) → Lot C

namespace OrdinalRule

/-- A profile-specific requirement may include a size restriction. -/
abbrev Test := ∀ {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C],
  Profile V C → Lot C → Prop
def can (B : Test) := ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
  (p : Profile V C), ∃ P, B p P
def meets (R : OrdinalRule) (B : Test) :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), B p (R V C p.pref)

theorem select (B : Test)
    (hi : ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p r : Profile V C) (P : Lot C), p.pref = r.pref → B p P → B r P) :
    can B ↔ ∃ R : OrdinalRule, meets R B := by
  constructor
  · intro h
    have choose_on (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
        (o : V → C → C → Prop) : ∃ P, ∀ p : Profile V C, p.pref = o → B p P := by
      by_cases h' : ∃ p : Profile V C, p.pref = o
      · obtain ⟨p,hp⟩ := h'
        obtain ⟨P,hP⟩ := h V C p
        exact ⟨P,fun r hr => hi V C p r P (hp.trans hr.symm) hP⟩
      · exact ⟨voters C,fun r hr => (h' ⟨r,hr⟩).elim⟩
    exact ⟨fun V C _ _ _ _ o => (choose_on V C o).choose,
      fun V C _ _ _ _ p => (choose_on V C p.pref).choose_spec p rfl⟩
  · rintro ⟨R,h⟩ V C _ _ _ _ p
    exact ⟨R V C p.pref,h V C p⟩

theorem metric (D : ℝ) :
    MetricBound D ↔ ∃ R : OrdinalRule, ∀ (V C : Type) [Fintype V] [Nonempty V]
      [Fintype C] [Nonempty C] (p : Profile V C), General D p (R V C p.pref) :=
  select (fun p P => General D p P) (fun _ _ _ _ _ _ _ _ _ h hp Y _ x a =>
    hp Y (x.report h.symm) a)

theorem across (I : Set ℝ) (D : ℝ) :
    Scope.full.lp I D ↔ ∃ R : OrdinalRule, ∀ (V C : Type) [Fintype V] [Nonempty V]
      [Fintype C] [Nonempty C] (p : Profile V C), Across I D p (R V C p.pref) := by
  have h : Scope.full.lp I D ↔ can (fun p P => Across I D p P) :=
    ⟨fun t V C _ _ _ _ p => t V C p trivial,fun t V C _ _ _ _ p _ => t V C p⟩
  exact h.trans (select _ (fun _ _ _ _ _ _ _ _ _ h hp s hs d x a =>
    hp s hs d (x.report h.symm) a))

theorem lp (s D : ℝ) :
    LpBound s D ↔ ∃ R : OrdinalRule, ∀ (V C : Type) [Fintype V] [Nonempty V]
      [Fintype C] [Nonempty C] (p : Profile V C), InLp s D p (R V C p.pref) :=
  select (fun p P => InLp s D p P) (fun _ _ _ _ _ _ _ _ _ h hp d x a =>
    hp d (x.report h.symm) a)

end OrdinalRule
end Voting
