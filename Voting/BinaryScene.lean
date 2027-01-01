import Voting.Model

/-! The binary metric of Section 3.2. Distinct candidates are one
unit apart. First-place supporters of the comparator sit at it and
all remaining voters occupy mutually equidistant sites. -/
noncomputable section
open scoped Classical
namespace Voting
section
variable {V C : Type}
def noFirst (p : Profile V C) (v : V) (a : C) := ¬ ∀ b, p.pref v a b
def won (p : Profile V C) (v : V) (a b : C) := ¬p.pref v b a

end

namespace BinaryScene
variable {V C : Type} (p : Profile V C) (a : C)

inductive Site (V C : Type)
  | name (b : C)
  | seat (i : V)
open Site

def side : Site V C → Bool
  | name _ => false
  | seat _ => true

def length : Site V C → Site V C → ℝ
  | name i,name j => bit (i ≠ j)
  | seat i,seat j => bit (i ≠ j)
  | seat v,name b | name b,seat v => 1/2 + bit (won p v a b)

theorem bounds (x y : Site V C) (h : x ≠ y) :
    1/2 ≤ length p a x y ∧ length p a x y ≤ 3/2 ∧
    (side x = side y → length p a x y = 1) := by
  cases x <;> cases y <;> simp [length,side] at h ⊢
  · norm_num [h]
  · rename_i b v
    constructor <;> linarith [bit_nn (won p v a b),bit_le (won p v a b)]
  · rename_i v b
    constructor <;> linarith [bit_nn (won p v a b),bit_le (won p v a b)]
  · norm_num [h]

theorem self (x : Site V C) : length p a x x = 0 := by cases x <;> simp [length]

theorem triangle (x y z : Site V C) :
    length p a x z ≤ length p a x y + length p a y z := by
  by_cases h : x = y
  · subst y; simp [self]
  by_cases h' : y = z
  · subst z; simp [self]
  obtain ⟨h₁,_,e₁⟩ := bounds p a x y h
  obtain ⟨h₂,_,e₂⟩ := bounds p a y z h'
  by_cases h'' : x = z
  · subst z; rw [self]; linarith
  obtain ⟨_,h₃,e₃⟩ := bounds p a x z h''
  have hb : side x = side y ∨ side y = side z ∨ side x = side z := by
    cases side x <;> cases side y <;> cases side z <;> simp
  rcases hb with h|h|h
  · linarith [e₁ h]
  · linarith [e₂ h]
  · linarith [e₃ h]

@[instance_reducible] def sites : MetricSpace (Site V C) where
  dist := length p a
  dist_self := self p a
  dist_comm := by
    rintro (_|_) (_|_) <;> simp [length,ne_comm]
  dist_triangle := triangle p a
  eq_of_dist_eq_zero := by
    intro x y h
    change length p a x y = 0 at h
    by_contra hn
    linarith [(bounds p a x y hn).1]

def location (v : V) : Site V C := if noFirst p v a then seat v else name a

theorem exact (v : V) (b : C) :
    length p a (location p a v) (name b) =
      bit (noFirst p v a)/2 + bit (won p v a b) := by
  by_cases hn : noFirst p v a
  · simp [location,hn,length]
  · have ht : ∀ i, p.pref v a i := not_not.mp hn
    have he : won p v a b ↔ a ≠ b :=
      ⟨fun h e => h (e ▸ p.self v b),fun h g => h (p.anti (ht b) g)⟩
    simp [location,hn,length,he]

def scene : letI := sites p a; Scene p (Site V C) := by
  letI := sites p a
  refine ⟨location p a,name,?_⟩
  · intro v i j h
    change length p a (location p a v) (name i) ≤ length p a (location p a v) (name j)
    rw [exact,exact]
    apply add_le_add_right
    by_cases hi : won p v a i
    · have hj : won p v a j := fun e => hi (p.trans h e)
      rw [bit_of hi,bit_of hj]
    · rw [bit_not hi]; exact bit_nn _

variable [Fintype V] [Nonempty V]

theorem cost (b : C) :
    letI := sites p a
    (scene p a).cost b =
      (voters V).E (fun v => bit (noFirst p v a))/2 +
        (voters V).E (fun v => bit (won p v a b)) := by
  change (voters V).E (fun v => length p a (location p a v) (name b)) = _
  simp only [exact,Lot.add,Lot.div]

end BinaryScene
open BinaryScene
variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
variable {p : Profile V C} {P : Lot C} {L : ℝ}
/-- Equation (binary), with vote shares in place of vote counts. -/
theorem General.binary (g : General (1+2*L) p P) (a : C) :
    P.E (fun b => (voters V).E (fun v => bit (won p v a b))) ≤
      L * (voters V).E (fun v => bit (noFirst p v a)) := by
  let := sites p a
  have h := g _ (scene p a) a
  rw [P.congr (cost p a),Lot.add,Lot.const,cost] at h
  have hw (v : V) : ¬won p v a a := fun h => h (p.self v a)
  simp only [bit_not (hw _),Lot.const] at h
  linarith

end Voting
