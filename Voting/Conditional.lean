import Voting.Trial
import Voting.Product

/-! Section 4.1. The conditional-law formulation of Lemma 4. Drawing a random
contingent plan before observing the voter and winner, and then using
its indicated triple, gives exactly the same class of conditional laws. -/
noncomputable section
open scoped Classical
namespace Voting
namespace Triple
variable {V C : Type} (p : Profile V C)
abbrev Labels (C : Type) := C × C × C
def allowed (v : V) (b : C) (z : Labels C) := p.pref v b z.1 ∧ p.pref v z.2.1 z.2.2
variable [Fintype C]
abbrev Laws (V C : Type) [Fintype C] := V → C → Lot (Labels C)
def Respects (R : Laws V C) := ∀ v b z, 0 < (R v b).w z → allowed p v b z

def repair (v : V) (b : C) (z : Labels C) :=
  if allowed p v b z then z else (b,b,b)
def plan (u : V × C → Labels C) : Choice p :=
  ⟨fun v b => repair p v b (u (v,b)), fun v b => by
    change allowed p v b (repair p v b (u (v,b)))
    unfold repair
    split
    · assumption
    · exact ⟨p.self _ _,p.self _ _⟩⟩

variable {p} [Fintype V]

theorem respects (Q : Lot (Choice p)) : Respects p (Choice.kernel Q) := by
  intro v b z h
  obtain ⟨k,hk⟩ := Q.law.exists_of_pos (A := fun i => i.val v b = z) h
  rw [← hk]
  exact k.property v b

theorem implement {R : Laws V C} (h : Respects p R) :
    ∃ Q : Lot (Choice p), Choice.kernel Q = R := by
  let _ : DecidableEq (V × C) := Classical.typeDecidableEq _
  let T := fun i : V × C => R i.1 i.2
  refine ⟨(Lot.family T).push (plan p),?_⟩
  funext v b
  apply Lot.eq_of_weights
  funext z
  change ((Lot.family T).push (plan p)).E (fun k => bit (k.val v b = z)) = _
  rw [Lot.push_E]
  have he := Lot.marginal T (v,b) (fun t => bit (repair p v b t = z))
  change (Lot.family T).E (fun u => bit (repair p v b (u (v,b)) = z)) = _
  rw [he]
  change ∑ t, (R v b).w t * bit (repair p v b t = z) = _
  have eq (t : Labels C) :
      (R v b).w t * bit (repair p v b t = z) = (R v b).w t * bit (t = z) := by
    rcases ((R v b).nn t).eq_or_lt with h0|hp
    · rw [← h0,zero_mul,zero_mul]
    · rw [repair,ite_eq_left (h _ _ _ hp)]
  simp only [eq]
  simp [bit]

variable (W : Lot V) (P : Lot C) (R : Laws V C)

def frequencyBy (f : Labels C → C) (j : C) :=
  W.E fun v => P.E fun b => (R v b).law (fun z => f z = j)

def balancedBy (L : ℝ) (a : C) := ∀ j,
  frequencyBy W P R Prod.fst j + L * frequencyBy W P R (fun z => z.2.2) j =
    bit (a = j) + L * frequencyBy W P R (fun z => z.2.1) j

/-- The balance of the label frequencies for voters of equal weights. -/
abbrev balanced [Nonempty V] (L : ℝ) (a : C) := balancedBy (voters V) P R L a

theorem frequency_eq (Q : Lot (Choice p)) (f : Labels C → C) (j : C) :
    frequencyBy W P (Choice.kernel Q) f j =
      (Choice.draws W P Q).law (fun w => f (w.2.2.val w.1 w.2.1) = j) := by
  simp only [frequencyBy,Choice.kernel,Lot.prob,Lot.push_E,Choice.draw_E]

theorem balanced_iff (Q : Lot (Choice p)) (L : ℝ) (a : C) :
    balancedBy W P (Choice.kernel Q) L a ↔ Choice.GoodBy W P Q L a := by
  unfold balancedBy
  simp_rw [frequency_eq]
  rfl

end Triple

/-- Lemma 4 for voters of weights `W`. -/
theorem conditional_certificateBy {V C : Type} [Fintype V] [Fintype C]
    {W : Lot V} {p : Profile V C} {a : C} {P : Lot C} {L : ℝ} (hl : 0 < L) :
    AgainstBy W (1+2*L) p P a ↔
    ∃ R : V → C → Lot (C × C × C), Triple.Respects p R ∧ Triple.balancedBy W P R L a := by
  rw [metric_certificateBy hl]
  constructor
  · rintro ⟨Q,h⟩
    exact ⟨Choice.kernel Q,Triple.respects Q,(Triple.balanced_iff W P Q L a).mpr h⟩
  · rintro ⟨R,hr,hb⟩
    obtain ⟨Q,rfl⟩ := Triple.implement hr
    exact ⟨Q,(Triple.balanced_iff W P Q L a).mp hb⟩

theorem conditional_certificate {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    {p : Profile V C} {a : C} {P : Lot C} {L : ℝ} (hl : 0 < L) :
    Against (1+2*L) p P a ↔
    ∃ R : V → C → Lot (C × C × C), Triple.Respects p R ∧ Triple.balanced P R L a :=
  conditional_certificateBy hl

end Voting
