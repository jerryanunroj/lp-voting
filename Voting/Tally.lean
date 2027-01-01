import Voting.SizeTools
import Voting.BinaryScene
import Mathlib.Data.Finset.Max

/-! Section 7.1. Counts used by the six tests. The three labels below are an arbitrary
ordering of the candidate set, so a change of orientation requires no
relabeling of either the voters or the lottery. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting.Tri
variable {V C : Type} {a b c : C}

structure Three (a b c : C) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  all : ∀ i, i = a ∨ i = b ∨ i = c

theorem Three.rotate (h : Three a b c) : Three b c a :=
  ⟨h.bc,h.ab.symm,h.ac.symm,fun i => by rcases h.all i with e|e|e <;> simp [e]⟩
theorem Three.swap (h : Three a b c) : Three a c b :=
  ⟨h.ac,h.ab,h.bc.symm,fun i => by rcases h.all i with e|e|e <;> simp [e]⟩
theorem Three.flip (h : Three a b c) : Three b a c := h.rotate.swap
theorem Three.sum [Fintype C] (h : Three a b c) (f : C → ℝ) :
    ∑ i, f i = f a + f b + f c := by
  have he : (univ : Finset C) = {a,b,c} := by ext i; simp [h.all i]
  rw [he,sum_insert (by simp [h.ab,h.ac]),sum_insert (by simp [h.bc]),sum_singleton,add_assoc]

theorem complete [Fintype C] (hc : Fintype.card C = 3) (hab : a ≠ b) :
    ∃ c, Three a b c := by
  let e := Fintype.equivFinOfCardEq hc
  have he := e.injective.ne hab
  have hx : ∃ k : Fin 3, e a ≠ k ∧ e b ≠ k := by
    by_cases h : e a ≠ 0 ∧ e b ≠ 0
    · exact ⟨0,h⟩
    by_cases h' : e a ≠ 1 ∧ e b ≠ 1
    · exact ⟨1,h'⟩
    exact ⟨2,by omega⟩
  obtain ⟨k,hk,hk'⟩ := hx
  refine ⟨e.symm k,hab,fun h => hk (by rw [h,e.apply_symm_apply]),
    fun h => hk' (by rw [h,e.apply_symm_apply]),?_⟩
  intro i
  have hi : e i = e a ∨ e i = e b ∨ e i = k := by omega
  exact hi.imp (fun h => e.injective h) (fun h => h.imp
    (fun h => e.injective h) (fun h => e.injective (by rw [h,e.apply_symm_apply])))

theorem rivals [Fintype C] (hc : Fintype.card C = 3) (a : C) : ∃ b c, Three a b c := by
  let e := Fintype.equivFinOfCardEq hc
  by_cases h : a = e.symm 0
  · exact ⟨e.symm 1,complete hc (by rw [h]; exact e.symm.injective.ne (by decide))⟩
  · exact ⟨e.symm 0,complete hc h⟩

theorem triple [Fintype C] (hc : Fintype.card C = 3) : ∃ a b c : C, Three a b c :=
  ⟨(Fintype.equivFinOfCardEq hc).symm 0,rivals hc _⟩

variable (p : Profile V C) (a b c : C)
def first (i : V) := ∀ x, p.pref i a x
def last (i : V) := ∀ x, p.pref i x a
def place (i : V) := p.pref i a b ∧ p.pref i b c
def second (i : V) := place p b a c i ∨ place p c a b i
def third (i : V) := place p b c a i ∨ place p c b a i
def notTop (i : V) := p.pref i b a ∨ p.pref i c a
def notBottom (i : V) := p.pref i b a ∨ p.pref i b c
def bottom (i : V) := p.pref i a b ∧ p.pref i c b

theorem Three.first_iff (d : Three a b c) (i : V) :
    first p a i ↔ p.pref i a b ∧ p.pref i a c := by
  refine ⟨fun h => ⟨h b,h c⟩,fun h j => ?_⟩
  rcases d.all j with rfl|rfl|rfl
  · exact p.self _ _
  · exact h.1
  · exact h.2
theorem Three.last_iff (d : Three a b c) (i : V) :
    last p a i ↔ p.pref i b a ∧ p.pref i c a := by
  refine ⟨fun h => ⟨h b,h c⟩,fun h j => ?_⟩
  rcases d.all j with rfl|rfl|rfl
  · exact p.self _ _
  · exact h.1
  · exact h.2

variable [Fintype V]
def cnt (A : V → Prop) := ∑ i, bit (A i)
theorem cnt_nat (A : V → Prop) : cnt A = ((univ.filter A).card:ℝ) := by simp [cnt,bit]
theorem cnt_nn (A : V → Prop) : 0 ≤ cnt A := by rw [cnt_nat]; positivity
theorem cnt_le (A : V → Prop) : cnt A ≤ Fintype.card V := by
  rw [cnt_nat]; exact_mod_cast card_le_univ _
theorem cnt_pos {A : V → Prop} : 0 < cnt A ↔ ∃ i, A i := by
  rw [cnt_nat,Nat.cast_pos,card_pos]
  simp [Finset.Nonempty]
theorem cnt_mono {A B : V → Prop} (h : ∀ i, A i → B i) : cnt A ≤ cnt B := by
  rw [cnt_nat,cnt_nat,Nat.cast_le]
  exact card_le_card (monotone_filter_right _ fun i _ => h i)
theorem cnt_compl (A : V → Prop) :
    cnt (fun i => ¬A i) = (Fintype.card V:ℝ) - cnt A := by
  simp [cnt,bit_comp,sum_sub_distrib]

def n (_p : Profile V C) : ℝ := Fintype.card V
def firsts := cnt (first p a)
def lasts := cnt (last p a)
def wins := cnt (fun i => won p i a b)
def miss := n p - firsts p a
def live := n p - lasts p a
def diff := wins p a b - wins p b a
def imb := firsts p a - lasts p a
def votes := cnt (place p a b c)

theorem npos [Nonempty V] : 0 < n p := by unfold n; positivity
theorem miss_nn : 0 ≤ miss p a := sub_nonneg.mpr (cnt_le _)
theorem live_nn : 0 ≤ live p a := sub_nonneg.mpr (cnt_le _)
theorem firsts_nn : 0 ≤ firsts p a := cnt_nn _
theorem lasts_nn : 0 ≤ lasts p a := cnt_nn _
theorem wins_nn : 0 ≤ wins p a b := cnt_nn _
@[simp] theorem wins_self : wins p a a = 0 := by simp [wins,won,cnt,bit]
@[simp] theorem diff_self : diff p a a = 0 := sub_self _
theorem diff_flip : diff p b a = -diff p a b := by unfold diff; ring

theorem wins_eq (h : a ≠ b) : wins p a b = cnt (fun i => p.pref i a b) := by
  unfold wins won
  simp only [p.flip h.symm]

theorem wins_pair (h : a ≠ b) : wins p a b + wins p b a = n p := by
  rw [wins_eq p a b h,wins]
  unfold won
  rw [cnt_compl]
  unfold n
  ring

theorem firsts_le (h : a ≠ b) : firsts p a ≤ wins p a b := by
  rw [wins_eq p a b h]; exact cnt_mono fun _ hi => hi b

theorem wins_miss : wins p a b ≤ miss p b := by
  have h : ∀ i, won p i a b → ¬first p b i := fun _ hi h' => hi (h' a)
  exact (cnt_mono h).trans_eq (cnt_compl _)

theorem wins_live : wins p a b ≤ live p a := by
  have h : ∀ i, won p i a b → ¬last p a i := fun _ hi h' => hi (h' b)
  exact (cnt_mono h).trans_eq (cnt_compl _)

theorem first_last (h : a ≠ b) : firsts p a + lasts p a ≤ n p := by
  have h1 := (firsts_le p a b h).trans (wins_live p a b)
  unfold live at h1
  linarith

theorem k_votes (d : Three a b c) : ∑ i, bit (notTop p a b c i) = miss p a := by
  have h : notTop p a b c = (fun i => ¬first p a i) := by
    ext i
    rw [Three.first_iff p a b c d]
    unfold notTop
    rw [← p.flip d.ab,← p.flip d.ac]
    tauto
  rw [h]
  exact cnt_compl _

theorem j_votes (d : Three a b c) : ∑ i, bit (notBottom p a b c i) = live p b := by
  have h : notBottom p a b c = (fun i => ¬last p b i) := by
    ext i
    rw [Three.last_iff p b a c d.flip]
    unfold notBottom
    rw [← p.flip d.ab,← p.flip d.bc.symm]
    tauto
  rw [h]
  exact cnt_compl _

theorem l_votes (d : Three a b c) : ∑ i, bit (bottom p a b c i) = lasts p b := by
  simp only [lasts,cnt,Three.last_iff p b a c d.flip,bottom]

theorem ab_votes (d : Three a b c) : ∑ i, bit (p.pref i a b) = wins p a b :=
  (wins_eq p a b d.ab).symm
theorem ac_votes (d : Three a b c) : ∑ i, bit (p.pref i a c) = wins p a c :=
  (wins_eq p a c d.ac).symm

end Voting.Tri
