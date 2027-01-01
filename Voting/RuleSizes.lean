import Voting.Rules
import Voting.Fixed

/-! Section 2.1. Ordinal selection at exact election sizes. The same argument
covers any condition on the electorate size, including no restriction. -/
noncomputable section
namespace Voting.OrdinalRule
variable (T : ℕ → Prop) (m : ℕ) (D : ℝ)

def atSize (B : Test) : Test := fun {V C} _ _ _ _ p P =>
  T (Fintype.card V) → Fintype.card C = m → B p P

theorem sizes (B : Test)
    (hi : ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p r : Profile V C) (P : Lot C), p.pref = r.pref → B p P → B r P) :
    (∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p : Profile V C), T (Fintype.card V) → Fintype.card C = m → ∃ P, B p P) ↔
      ∃ R : OrdinalRule, meets R (atSize T m B) := by
  rw [← select _ (fun V C _ _ _ _ p r P h hp ht hm => hi V C p r P h (hp ht hm))]
  constructor
  · intro h V C _ _ _ _ p
    by_cases h' : T (Fintype.card V) ∧ Fintype.card C = m
    · obtain ⟨P,hP⟩ := h V C p h'.1 h'.2
      exact ⟨P,fun _ _ => hP⟩
    · exact ⟨voters C,fun hv hc => (h' ⟨hv,hc⟩).elim⟩
  · intro h V C _ _ _ _ p hv hc
    obtain ⟨P,hP⟩ := h V C p
    exact ⟨P,hP hv hc⟩

theorem metric_sizes :
    Exact.met T m D ↔ ∃ R : OrdinalRule, meets R (atSize T m (fun p P => General D p P)) :=
  sizes T m _ (fun _ _ _ _ _ _ _ _ _ h hp Y _ x a => hp Y (x.report h.symm) a)

theorem lp_sizes (s : ℝ) :
    Exact.lp s T m D ↔ ∃ R : OrdinalRule, meets R (atSize T m (fun p P => InLp s D p P)) :=
  sizes T m _ (fun _ _ _ _ _ _ _ _ _ h hp d x a => hp d (x.report h.symm) a)

theorem across_sizes (I : Set ℝ) :
    Exact.across I T m D ↔ ∃ R : OrdinalRule,
      meets R (atSize T m (fun p P => Across I D p P)) :=
  sizes T m _ (fun _ _ _ _ _ _ _ _ _ h hp s hs d x a => hp s hs d (x.report h.symm) a)

theorem fixed_sizes (Y : Type) [MetricSpace Y] :
    Fixed.bound Y T m D ↔ ∃ R : OrdinalRule,
      meets R (atSize T m (fun p P => Fixed.OK Y D p P)) :=
  sizes T m _ (fun _ _ _ _ _ _ _ _ _ h hp x hx a =>
    hp (x.report h.symm) (x.strict_report h.symm hx) a)

theorem weak_sizes (Y : Type) [MetricSpace Y] :
    Fixed.weak Y T m D ↔ ∃ R : OrdinalRule,
      meets R (atSize T m (fun p P => ∀ (x : Scene p Y) a, P.E x.cost ≤ D*x.cost a)) :=
  sizes T m _ (fun _ _ _ _ _ _ _ _ _ h hp x a => hp (x.report h.symm) a)

/-! A rule with no finite guarantee contributes no point to the infimum
of finite distortions. The hypothesis T n ensures a nonempty domain. -/

def metricAt (R : OrdinalRule) (d : ℝ) := meets R (atSize T m (fun p P => General d p P))
def lpAt (s : ℝ) (R : OrdinalRule) (d : ℝ) := meets R (atSize T m (fun p P => InLp s d p P))
def acrossAt (I : Set ℝ) (R : OrdinalRule) (d : ℝ) :=
  meets R (atSize T m (fun p P => Across I d p P))
def strictAt (Y : Type) [MetricSpace Y] (R : OrdinalRule) (d : ℝ) :=
  meets R (atSize T m (fun p P => Fixed.OK Y d p P))
def weakAt (Y : Type) [MetricSpace Y] (R : OrdinalRule) (d : ℝ) :=
  meets R (atSize T m (fun p P => ∀ (x : Scene p Y) a, P.E x.cost ≤ d*x.cost a))

open Set
variable {T m} {n : ℕ} (hn : 0 < n) (hm : 0 < m) (ht : T n)
include hn hm ht

theorem metric_value :
    Exact.dm T m = sInf (distortions (metricAt T m)) := by
  refine opt _ _ (metric_sizes T m) ?_ ?_
  · intro R
    simp only [metricAt,meets,atSize,General,ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const (continuous_id.mul continuous_const)
  · intro R d h
    exact Exact.met.one ht hn hm ((metric_sizes T m d).mpr ⟨R,h⟩)

theorem lp_value (s : ℝ) :
    Exact.dl s T m = sInf (distortions (lpAt T m s)) := by
  refine opt _ _ (fun d => lp_sizes T m d s) ?_ ?_
  · intro R
    simp only [lpAt,meets,atSize,InLp,ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const (continuous_id.mul continuous_const)
  · intro R d h
    exact Exact.lp.one ht hn hm ((lp_sizes T m d s).mpr ⟨R,h⟩)

theorem across_value {I : Set ℝ} (hI : I.Nonempty) :
    Exact.da I T m = sInf (distortions (acrossAt T m I)) := by
  refine opt _ _ (fun d => across_sizes T m d I) ?_ ?_
  · intro R
    simp only [acrossAt,meets,atSize,Across,InLp,ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const (continuous_id.mul continuous_const)
  · intro R d h
    exact Exact.across.one ht hn hm hI ((across_sizes T m d I).mpr ⟨R,h⟩)

variable (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]

theorem strict_value :
    Fixed.value Y T m = sInf (distortions (strictAt T m Y)) := by
  refine opt _ _ (fun d => fixed_sizes T m d Y) ?_ ?_
  · intro R
    simp only [strictAt,meets,atSize,Fixed.OK,ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const (continuous_id.mul continuous_const)
  · intro R d h
    exact Fixed.one hn hm ((fixed_sizes T m d Y).mpr ⟨R,h⟩) ht

theorem weak_value :
    Fixed.weakValue Y T m = sInf (distortions (weakAt T m Y)) := by
  refine opt _ _ (fun d => weak_sizes T m d Y) ?_ ?_
  · intro R
    simp only [weakAt,meets,atSize,ofPred_forall]
    repeat' apply isClosed_iInter; intro
    exact isClosed_le continuous_const (continuous_id.mul continuous_const)
  · intro R d h
    exact Fixed.one hn hm (Fixed.weak_bound ((weak_sizes T m d Y).mpr ⟨R,h⟩)) ht

end Voting.OrdinalRule
