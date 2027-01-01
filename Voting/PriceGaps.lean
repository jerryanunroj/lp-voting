import Voting.Tally
import Voting.PriceTest

/-! Section 7.1. Suffix minima and the maximum drop split exactly
across the two price gaps. These are the three quantities used in
the nonnegative remainders of the six-inequality proof. -/
noncomputable section
namespace Voting.Tri
open Price

section
variable {V C X : Type} [MetricSpace X] {p : Profile V C}
  (x : Scene p X) (a b c : C)

def Y := dist (x.z a) (x.z c)
def U := dist (x.z a) (x.z b) - dist (x.z a) (x.z c)

def e₀ (i : V) := 2*dist (x.v i) (x.z a) -
  (Y x a c * bit (notTop p a b c i) + U x a b c * bit (notBottom p a b c i))
def e₁ (i : V) :=
  Y x a c * bit (p.pref i a b) + U x a b c * bit (bottom p a b c i) -
    (dist (x.v i) (x.z b) - dist (x.v i) (x.z a))
def e₂ (i : V) := Y x a c * bit (p.pref i a c) -
    (dist (x.v i) (x.z c) - dist (x.v i) (x.z a))

end

variable {V C : Type} [Fintype C] {p : Profile V C} {a b c : C}
  {t : C → ℝ} {y u : ℝ}

theorem drop_split (d : Three a b c) (ha : t a = 0) (hb : t b = y+u) (hc : t c = y)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (i : V) :
    drop p a t i = y*bit (notTop p a b c i) + u*bit (notBottom p a b c i) := by
  let r := y*bit (notTop p a b c i) + u*bit (notBottom p a b c i)
  have hr : 0 ≤ r := add_nonneg (mul_nonneg hy (bit_nn _)) (mul_nonneg hu (bit_nn _))
  apply le_antisymm
  · have hy' (h : notTop p a b c i) : y ≤ r := by
      unfold r
      rw [bit_of h,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg hu (bit_nn _))
    have hu' (h : notBottom p a b c i) : u ≤ r := by
      unfold r
      rw [bit_of h,mul_one]
      exact le_add_of_nonneg_left (mul_nonneg hy (bit_nn _))
    have bound (j k) (h : p.pref i j k) : t j - t k ≤ r := by
      rcases d.all j with rfl|rfl|rfl <;> rcases d.all k with rfl|rfl|rfl <;>
        simp only [ha,hb,hc] <;> try linarith
      · unfold r
        rw [bit_of (show notTop p _ _ _ i from .inl h),
          bit_of (show notBottom p _ _ _ i from .inl h)]
        linarith
      · linarith [hu' (.inr h)]
      · linarith [hy' (.inr h)]
    exact bound _ _ (maximum p a t i).choose_spec.1
  · have low (j k) (h : p.pref i j k) : t j - t k ≤ drop p a t i :=
      (maximum p a t i).choose_spec.2 j k h
    by_cases ht : notTop p a b c i
    · rw [bit_of ht,mul_one]
      by_cases hl : notBottom p a b c i
      · rw [bit_of hl,mul_one]
        have h : p.pref i b a := ht.elim id (fun h => hl.elim id (fun g => p.trans g h))
        linarith [low b a h]
      · rw [bit_not hl,mul_zero,add_zero]
        have h : p.pref i c a := ht.resolve_left (fun g => hl (.inl g))
        linarith [low c a h]
    · rw [bit_not ht,mul_zero,zero_add]
      by_cases hl : notBottom p a b c i
      · rw [bit_of hl,mul_one]
        have h : p.pref i b c := hl.resolve_left (fun g => ht (.inl g))
        linarith [low b c h]
      · rw [bit_not hl,mul_zero]
        exact Price.nonneg _ _ _ _

theorem suffix_far (d : Three a b c) (ha : t a = 0) (hb : t b = y+u) (hc : t c = y)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (i : V) :
    suffix p t i b = y*bit (p.pref i a b) + u*bit (bottom p a b c i) := by
  have low (k) (h : p.pref i b k) : suffix p t i b ≤ t k :=
    (minimum p t i b).choose_spec.2 k h
  have high (k) (h : p.pref i b k) :
      y*bit (p.pref i a b) + u*bit (bottom p a b c i) ≤ t k := by
    rcases d.all k with hk|hk|hk <;> subst k
    · have he := (p.flip d.ab i).mpr h
      have hn : ¬bottom p a b c i := fun g => he g.1
      rw [bit_not he,bit_not hn,ha]; linarith
    · rw [hb]
      gcongr <;> exact mul_le_of_le_one_right (by assumption) (bit_le _)
    · have he := (p.flip d.bc.symm i).mpr h
      have hn : ¬bottom p a b c i := fun g => he g.2
      rw [bit_not hn,hc,mul_zero,add_zero]
      exact mul_le_of_le_one_right hy (bit_le _)
  refine le_antisymm ?_ (high _ (minimum p t i b).choose_spec.1)
  by_cases ht : p.pref i a b
  · rw [bit_of ht,mul_one]
    by_cases hl : p.pref i c b
    · rw [bit_of (show bottom p a b c i from ⟨ht,hl⟩),mul_one]
      exact (low b (p.self _ _)).trans_eq hb
    · linarith [low c ((p.flip d.bc.symm i).mp hl),mul_nonneg hu (bit_nn (bottom p a b c i))]
  · rw [bit_not ht,mul_zero]
    exact (low a ((p.flip d.ab i).mp ht)).trans
      (by rw [ha,zero_add]; exact mul_nonneg hu (bit_nn _))

theorem suffix_near (d : Three a b c) (ha : t a = 0) (hb : t b = y+u) (hc : t c = y)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (i : V) :
    suffix p t i c = y*bit (p.pref i a c) := by
  have high (k) (h : p.pref i c k) : y*bit (p.pref i a c) ≤ t k := by
    rcases d.all k with hk|hk|hk <;> subst k
    · rw [bit_not ((p.flip d.ac i).mpr h),ha,mul_zero]
    · rw [hb]
      exact (mul_le_of_le_one_right hy (bit_le _)).trans (le_add_of_nonneg_right hu)
    · rw [hc]; exact mul_le_of_le_one_right hy (bit_le _)
  refine le_antisymm ?_ (high _ (minimum p t i c).choose_spec.1)
  by_cases ht : p.pref i a c
  · rw [bit_of ht,mul_one]
    exact (bounds p a t i c).1.trans_eq hc
  · rw [bit_not ht,mul_zero]
    exact ((minimum p t i c).choose_spec.2 a ((p.flip d.ac i).mp ht)).trans_eq ha

theorem price_gaps {X : Type} [MetricSpace X] (x : Scene p X) (d : Three a b c)
    (h : 0 ≤ U x a b c) (i : V) :
    let prices := fun j => dist (x.z a) (x.z j)
    e₀ x a b c i = 2*dist (x.v i) (x.z a) - drop p a prices i ∧
    e₁ x a b c i = suffix p prices i b - (dist (x.v i) (x.z b) - dist (x.v i) (x.z a)) ∧
    e₂ x a c i = suffix p prices i c - (dist (x.v i) (x.z c) - dist (x.v i) (x.z a)) := by
  let t := fun j => dist (x.z a) (x.z j)
  have hb : t b = Y x a c + U x a b c := by unfold t Y U; ring
  have ha : t a = 0 := dist_self _
  have hc : t c = Y x a c := rfl
  have hy : 0 ≤ Y x a c := dist_nonneg
  dsimp only
  rw [drop_split d ha hb hc hy h,suffix_far d ha hb hc hy h,suffix_near d ha hb hc hy h]
  exact ⟨rfl,rfl,rfl⟩

end Voting.Tri
