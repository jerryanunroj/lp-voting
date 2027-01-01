import Voting.Scope
import Voting.Kernel

/-! A benchmark for one profile and its restrictions. The strict gain will be
uniform over profiles having this benchmark, at any dimension and any size. -/
noncomputable section
namespace Voting
variable {V C : Type} [Fintype V] [Nonempty V]
  {p : Profile V C} {D H : ℝ}

/-- Each nonempty subelection admits a lottery with this general metric bound. -/
def Hereditary (D : ℝ) (p : Profile V C) : Prop :=
  ∀ (B : Type) [Fintype B] [Nonempty B] (r : Profile V B) (f : B → C),
    Function.Injective f → (∀ i b, r.rank i b = p.rank i (f b)) → ∃ P, General D r P

theorem Hereditary.mono (h : Hereditary D p) (hd : D ≤ H) : Hereditary H p := by
  intro B _ _ r f hf hr
  obtain ⟨P,hP⟩ := h B r f hf hr
  exact ⟨P,fun _ _ x a => (hP _ x a).trans (mul_le_mul_of_nonneg_right hd (x.nn a))⟩

theorem Hereditary.restrict (h : Hereditary D p) (I : Finset C) :
    Hereditary D (p.restrict I) := by
  intro B _ _ r f hf hr
  exact h B r (fun b => (f b).val) (Subtype.val_injective.comp hf) hr

theorem Hereditary.self [Fintype C] [Nonempty C] (h : Hereditary D p) : ∃ P, General D p P :=
  h C p id Function.injective_id (fun _ _ => rfl)

theorem Scope.met.inherit [Fintype C] {S : Scope} (h : S.met D) (hg : S.good V C) : Hereditary D p := by
  intro B _ _ r f hf _
  exact h V B r (S.sub hg (Fintype.card_le_of_injective f hf))

theorem General.enlarge {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    {p : Profile V C} {P : Lot C} {D E : ℝ} (h : General D p P) (hd : D ≤ E) :
    General E p P := fun X _ x a => (h X x a).trans (mul_le_mul_of_nonneg_right hd (x.nn a))

end Voting
