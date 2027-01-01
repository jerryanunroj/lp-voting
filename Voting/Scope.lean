import Voting.Model

/-! Families of electorate and candidate sizes. The only structural
requirement is closure under deleting candidates. -/
noncomputable section
namespace Voting

structure Scope where
  ok : ℕ → ℕ → Prop
  sub : ∀ {n m k}, ok n m → k ≤ m → ok n k

namespace Scope
def full : Scope := ⟨fun _ _ => True, fun _ _ => trivial⟩
def upto (k : ℕ) : Scope := ⟨fun _ m => m ≤ k, fun h g => le_trans g h⟩
def fixed (n k : ℕ) : Scope :=
  ⟨fun v m => v = n ∧ m ≤ k, fun h g => ⟨h.1,le_trans g h.2⟩⟩

variable (S : Scope)
def good (V C : Type) [Fintype V] [Fintype C] := S.ok (Fintype.card V) (Fintype.card C)
def met (D : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), S.good V C → ∃ P : Lot C, General D p P
/-- One lottery per profile works for all exponents in `I`. -/
def lp (I : Set ℝ) (D : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), S.good V C → ∃ P : Lot C, Across I D p P
def dm := sInf {d : ℝ | S.met d}
def dl (I : Set ℝ) := sInf {d : ℝ | S.lp I d}

theorem met_full (D : ℝ) : full.met D ↔ MetricBound D :=
  ⟨fun h V C _ _ _ _ p => h V C p trivial,fun h V C _ _ _ _ p _ => h V C p⟩
theorem lp_full (s D : ℝ) : full.lp {s} D ↔ LpBound s D := by
  refine ⟨fun h V C _ _ _ _ p => ?_,fun h V C _ _ _ _ p _ => ?_⟩
  · obtain ⟨P,hP⟩ := h V C p trivial
    exact ⟨P,hP s rfl⟩
  · obtain ⟨P,hP⟩ := h V C p
    exact ⟨P,fun t ht => ht ▸ hP⟩
@[simp] theorem dm_full : full.dm = DMet := by simp [dm,DMet,met_full]
@[simp] theorem dl_full (s : ℝ) : full.dl {s} = DLp s := by simp [dl,DLp,lp_full]

variable {S} {D H : ℝ} {I : Set ℝ}
theorem met.mono (h : S.met D) (hle : D ≤ H) : S.met H := by
  intro V C _ _ _ _ p hp
  obtain ⟨P,hP⟩ := h V C p hp
  exact ⟨P,fun _ _ x a => (hP _ x a).trans (mul_le_mul_of_nonneg_right hle (x.nn a))⟩
theorem lp.mono (h : S.lp I D) (hle : D ≤ H) : S.lp I H := by
  intro V C _ _ _ _ p hp
  obtain ⟨P,hP⟩ := h V C p hp
  exact ⟨P,hP.mono hle⟩
end Scope
end Voting
