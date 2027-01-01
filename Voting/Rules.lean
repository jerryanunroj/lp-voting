import Voting.Reporting

/-! Section 2.1. Identify the infimum in the comparator formulation with the
infimum of the distortions of ordinal rules. A rule without any
finite guarantee does not contribute a point to the latter set. -/
noncomputable section
open Set
namespace Voting.OrdinalRule

def met (R : OrdinalRule) (D : ℝ) := ∀ (V C : Type) [Fintype V] [Nonempty V]
  [Fintype C] [Nonempty C] (p : Profile V C), General D p (R V C p.pref)
def meetsLp (s : ℝ) (R : OrdinalRule) (D : ℝ) := ∀ (V C : Type) [Fintype V] [Nonempty V]
  [Fintype C] [Nonempty C] (p : Profile V C), InLp s D p (R V C p.pref)
def meetsAcross (I : Set ℝ) (R : OrdinalRule) (D : ℝ) := ∀ (V C : Type) [Fintype V]
  [Nonempty V] [Fintype C] [Nonempty C] (p : Profile V C), Across I D p (R V C p.pref)

theorem met_closed (R : OrdinalRule) : IsClosed {d | met R d} := by
  simp only [met,General,ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem across_closed (I : Set ℝ) (R : OrdinalRule) : IsClosed {d | meetsAcross I R d} := by
  simp only [meetsAcross,Across,InLp,ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem lp_closed (s : ℝ) (R : OrdinalRule) : IsClosed {d | meetsLp s R d} := by
  simp only [meetsLp,InLp,ofPred_forall]
  repeat' apply isClosed_iInter; intro
  exact isClosed_le continuous_const (continuous_id.mul continuous_const)

/-- A profile with one voter and one candidate. -/
def single : Profile Unit Unit := ⟨fun _ _ => 0,fun _ _ _ _ => Subsingleton.elim _ _⟩

/-- The distortions of the rules that have one. -/
def distortions (B : OrdinalRule → ℝ → Prop) :=
  {D : ℝ | ∃ R : OrdinalRule, IsLeast {d | B R d} D}

theorem opt (A : ℝ → Prop) (B : OrdinalRule → ℝ → Prop)
    (ha : ∀ d, A d ↔ ∃ R : OrdinalRule, B R d)
    (hc : ∀ R, IsClosed {d | B R d}) (hb : ∀ R d, B R d → 1 ≤ d) :
    sInf {d | A d} = sInf (distortions B) := by
  apply csInf_eq_csInf_of_forall_exists_le
  · intro d hd
    obtain ⟨R,h⟩ := (ha d).mp hd
    have hl := (hc R).isLeast_csInf ⟨d,h⟩ ⟨1,hb R⟩
    exact ⟨_,⟨R,hl⟩,hl.2 h⟩
  · rintro d ⟨R,h⟩
    exact ⟨d,(ha d).mpr ⟨R,h.1⟩,le_rfl⟩

/-- `D_Met` is the infimum of the distortions of ordinal rules. -/
theorem metric_optimum : DMet = sInf (distortions met) :=
  opt MetricBound met metric met_closed (fun _ _ h => (h Unit Unit single).one)

/-- `D_s` is the infimum of the distortions in `ℓ_s` of ordinal rules. -/
theorem lp_optimum (s : ℝ) : DLp s = sInf (distortions (meetsLp s)) :=
  opt (LpBound s) (meetsLp s) (lp s) (lp_closed s) (fun _ _ h => (h Unit Unit single).one)

theorem across_optimum {I : Set ℝ} (hI : I.Nonempty) :
    Scope.full.dl I = sInf (distortions (meetsAcross I)) :=
  opt (Scope.full.lp I) (meetsAcross I) (across I) (across_closed I)
    (fun _ _ h => (h Unit Unit single).one hI)

end Voting.OrdinalRule
