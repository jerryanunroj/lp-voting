import Voting.PriceTest
import Voting.Dual
import Mathlib.Data.Fintype.Pi

/-! Section 4.1. Pure admissible choices and the finite game associated to a comparator. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting
variable {V C : Type} (p : Profile V C)

def Choice := {k : V → C → C × C × C //
  ∀ v b, p.pref v b (k v b).1 ∧ p.pref v (k v b).2.1 (k v b).2.2}

instance : Nonempty (Choice p) :=
  ⟨⟨(fun _ b => (b,b,b)),fun v b => ⟨p.self v b,p.self v b⟩⟩⟩

instance [Fintype V] [Fintype C] : Fintype (Choice p) := by
  unfold Choice
  exact Fintype.ofFinite _

abbrev Sample := V × C × Choice p
namespace Sample
variable {p}
def v (w : Sample p) := w.1
def b (w : Sample p) := w.2.1
def s (w : Sample p) := (w.2.2.val (v w) (b w)).1
def c (w : Sample p) := (w.2.2.val (v w) (b w)).2.1
def f (w : Sample p) := (w.2.2.val (v w) (b w)).2.2
theorem bs (w : Sample p) : p.pref (v w) (b w) (s w) := (w.2.2.property _ _).1
theorem cf (w : Sample p) : p.pref (v w) (c w) (f w) := (w.2.2.property _ _).2
def G (L : ℝ) (t : C → ℝ) (w : Sample p) := L*t (c w) - t (s w) - L*t (f w)
end Sample

variable [Fintype V] [Fintype C]
namespace Choice
variable {p} {W : Lot V} {L : ℝ} {P : Lot C}
open Sample

def pay (W : Lot V) (P : Lot C) (L : ℝ) (t : C → ℝ) (k : Choice p) :=
  W.E fun v => P.E fun b => G L t (p := p) (v,b,k)

/-- An independent voter, winner and policy, for voters of weights `W`. -/
def draws (W : Lot V) (P : Lot C) (Q : Lot (Choice p)) : Lot (Sample p) := W.prod (P.prod Q)
theorem draw_E (Q : Lot (Choice p)) (g : Sample p → ℝ) :
    (draws W P Q).E g = W.E (fun v => P.E fun b => Q.E fun k => g (v,b,k)) := by
  simp only [draws,Lot.prod_E]

theorem pay_E (Q : Lot (Choice p)) (t : C → ℝ) :
    (draws W P Q).E (G L t) = Q.E (pay W P L t) := by
  rw [draw_E]
  unfold pay
  rw [Q.swap]
  exact Lot.congr _ (fun i => P.swap Q (fun j k => G L t (i,j,k)))

theorem respond {a : C} (g : AgainstBy W (1+2*L) p P a) (t : C → ℝ)
    (ha : t a = 0) :
    ∃ k : Choice p, 0 ≤ pay W P L t k := by
  let k : Choice p := ⟨fun v b => (Price.pick p t v b,Price.pair p a t v),
    fun v b => ⟨(Price.minimum p t v b).choose_spec.1,(Price.maximum p a t v).choose_spec.1⟩⟩
  refine ⟨k,?_⟩
  have eq (v b) : G L t (p := p) (v,b,k) = L*Price.drop p a t v - Price.suffix p t v b := by
    change L * t (Price.pair p a t v).1 - t (Price.pick p t v b) -
      L * t (Price.pair p a t v).2 = _
    unfold Price.drop Price.suffix
    ring
  unfold pay
  simp only [eq,Lot.sub,Lot.const,Lot.mul]
  exact sub_nonneg.mpr (g.prices t ha)

def basis (a j k : C) := bit (k = j ∧ k ≠ a)
def rm (a : C) (t : C → ℝ) (k : C) := if k = a then 0 else t k

omit [Fintype V] in
theorem expand (a : C) (t : C → ℝ) (k : C) : ∑ j, t j * basis a j k = rm a t k := by
  by_cases h : k = a <;> simp [basis,bit,rm,h]

omit [Fintype V] in
theorem expand_G (a : C) (t : C → ℝ) (w : Sample p) :
    ∑ j, t j * G L (basis a j) w = G L (rm a t) w := by
  unfold G
  simp only [← expand,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem expand_pay (a : C) (t : C → ℝ) (k : Choice p) :
    ∑ j, t j * pay W P L (basis a j) k = pay W P L (rm a t) k := by
  unfold pay
  simp only [← Lot.mul,← Lot.sum]
  simp_rw [expand_G]

/-- Conditional on the two observed coordinates, evaluate the policy
sampled from Q. Only the chosen triple is used. -/
def kernel (Q : Lot (Choice p)) (i : V) (j : C) : Lot (C × C × C) :=
  Q.push (fun k => k.val i j)

/-- The frequency condition on all three labels, including a. -/
def GoodBy (W : Lot V) (P : Lot C) (Q : Lot (Choice p)) (L : ℝ) (a : C) : Prop :=
  ∀ j, (draws W P Q).law (fun w => s w = j) + L * (draws W P Q).law (fun w => f w = j) =
    bit (a = j) + L * (draws W P Q).law (fun w => c w = j)

/-- The frequency condition for voters of equal weights. -/
abbrev Good [Nonempty V] (P : Lot C) (Q : Lot (Choice p)) (L : ℝ) (a : C) : Prop :=
  GoodBy (voters V) P Q L a

theorem GoodBy.integrate {a : C} {Q : Lot (Choice p)} (h : GoodBy W P Q L a) (t : C → ℝ) :
    (draws W P Q).E (G L t) = -t a := by
  let q := draws W P Q
  have e (d : Sample p → C) :
      ∑ j, q.law (fun w => d w = j) * t j = q.E (fun w => t (d w)) :=
    q.push_E d t
  have he := sum_congr (s₁ := univ) rfl (fun j _ => congrArg (fun r : ℝ => r * t j) (h j))
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at he
  have ea : ∑ j, bit (a = j) * t j = t a := by simp [bit]
  rw [e s,e f,e c,ea] at he
  unfold G
  simp only [Lot.sub,Lot.mul]
  unfold q at he
  linarith

theorem exists_goodBy {a : C} (g : AgainstBy W (1+2*L) p P a) :
    ∃ Q : Lot (Choice p), GoodBy W P Q L a := by
  let M (i : Choice p) (j : C) := pay W P L (basis a j) i
  have h (t : C → ℝ) : ∃ i : Choice p, 0 ≤ ∑ j, t j * M i j := by
    obtain ⟨i,hi⟩ := respond g (rm a t) (by simp [rm])
    exact ⟨i,by unfold M; rwa [expand_pay]⟩
  obtain ⟨Q,hQ⟩ := balance_zero M h
  have zero (t : C → ℝ) (ha : t a = 0) : (draws W P Q).E (G L t) = 0 := by
    have hr : rm a t = t := by
      ext k
      by_cases e : k = a <;> simp [rm,e,ha]
    have ht' : (∑ j, t j * Q.E (fun i => M i j)) = 0 := by simp [hQ]
    unfold M at ht'
    rw [pay_E]
    simp only [← Lot.mul,← Lot.sum,expand_pay,hr] at ht'
    exact ht'
  refine ⟨Q,fun j => ?_⟩
  have he := zero (fun k => bit (k = j) - bit (a = j)) (sub_self _)
  unfold G at he
  simp only [Lot.sub,Lot.mul,Lot.const] at he
  simp only [Lot.prob]
  linarith

theorem exists_good [Nonempty V] {a : C} (g : Against (1+2*L) p P a) :
    ∃ Q : Lot (Choice p), Good P Q L a := exists_goodBy g

end Choice
end Voting
