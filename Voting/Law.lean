import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.NormNum

/-! A probability law with finite additivity. Events are predicates. -/
noncomputable section
namespace Voting

structure Law (Ω : Type) where
  pr : (Ω → Prop) → ℝ
  all : pr (fun _ => True) = 1
  nonneg : ∀ A, 0 ≤ pr A
  add : ∀ A B, (∀ w, A w → B w → False) → pr (fun w => A w ∨ B w) = pr A + pr B

instance {Ω : Type} : CoeFun (Law Ω) (fun _ => (Ω → Prop) → ℝ) := ⟨Law.pr⟩
namespace Law
variable {Ω α : Type} (P : Law Ω) {A B C : Ω → Prop}

theorem eq (h : ∀ w, A w ↔ B w) : P A = P B :=
  congrArg _ (funext fun w => propext (h w))

@[simp] theorem none : P (fun _ => False) = 0 := by
  have h := P.add (fun _ => False) (fun _ => False) (by tauto)
  simp only [or_self] at h
  linarith

theorem split (A B : Ω → Prop) :
    P A = P (fun w => A w ∧ B w) + P (fun w => A w ∧ ¬B w) := by
  rw [← P.add _ _ (by tauto)]
  exact P.eq (by tauto)

theorem mono (h : ∀ w, A w → B w) : P A ≤ P B := by
  have e : P (fun w => B w ∧ A w) = P A := P.eq (fun w => and_iff_right_of_imp (h w))
  have b := P.split B A
  linarith [P.nonneg (fun w => B w ∧ ¬ A w)]

theorem le_one (A : Ω → Prop) : P A ≤ 1 := by
  rw [← P.all]
  exact P.mono (by simp)

theorem compl (A : Ω → Prop) : P (fun w => ¬A w) = 1 - P A := by
  have h := P.split (fun _ => True) A
  simp only [true_and, P.all] at h
  linarith

theorem sub (h : ∀ w, B w → A w) : P (fun w => A w ∧ ¬B w) = P A - P B := by
  have e : P (fun w => A w ∧ B w) = P B := P.eq (fun w => and_iff_right_of_imp (h w))
  linarith [P.split A B]

theorem disj (h : ∀ w, A w → B w → False) : P A + P B ≤ 1 :=
  (P.add A B h).symm.le.trans (P.le_one _)

theorem disj_le (h : ∀ w, A w → B w → False) (hA : ∀ w, A w → C w)
    (hB : ∀ w, B w → C w) : P A + P B ≤ P C := by
  rw [← P.add _ _ h]
  exact P.mono (fun w hw => hw.elim (hA w) (hB w))

theorem union_le (A B : Ω → Prop) : P (fun w => A w ∨ B w) ≤ P A + P B := by
  rw [P.split _ A]
  exact add_le_add (P.mono (fun _ h => h.2))
    (P.mono (fun _ h => h.1.resolve_left h.2))

theorem cover (h : ∀ w, C w → A w ∨ B w) : P C ≤ P A + P B :=
  (P.mono h).trans (P.union_le _ _)

theorem exists_of_pos (h : 0 < P A) : ∃ w, A w := by
  by_contra! hn
  have e : P A = 0 := (P.eq (B := fun _ => False) (by simp [hn])).trans P.none
  exact h.ne' e

def map (f : Ω → α) : Law α where
  pr A := P (fun w => A (f w))
  all := P.all
  nonneg _ := P.nonneg _
  add _ _ h := P.add _ _ (fun w => h (f w))

@[simp] theorem map_apply (f : Ω → α) (A : α → Prop) :
    (P.map f) A = P (fun w => A (f w)) := rfl

theorem mono_ae {G : Ω → Prop} (hg : P G = 1) (h : ∀ w, G w → A w → B w) :
    P A ≤ P B := by
  have : P A ≤ P B + P (fun w => ¬ G w) := P.cover (fun w hw => or_iff_not_imp_right.mpr
    (fun hn => h w (not_not.mp hn) hw))
  rwa [P.compl, hg, sub_self, add_zero] at this

theorem eq_ae {G : Ω → Prop} (hg : P G = 1) (h : ∀ w, G w → (A w ↔ B w)) :
    P A = P B :=
  le_antisymm (P.mono_ae hg fun w hw => (h w hw).mp) (P.mono_ae hg fun w hw => (h w hw).mpr)

theorem inter_full (h : P A = 1) (g : P B = 1) : P (fun w => A w ∧ B w) = 1 :=
  (P.eq_ae h fun _ hw => and_iff_right hw).trans g

theorem of_full (h : P A = 1) (g : ∀ w, A w → B w) : P B = 1 :=
  le_antisymm (P.le_one _) (h ▸ P.mono g)

end Law
end Voting

