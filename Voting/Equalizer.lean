import Voting.Six
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Section 7.2. Invert the skew perturbation of the identity and
use the positive sum of the entries of H⁻¹1 to fix the common margin.
Changing the sign of the perturbation gives the row weights. -/
noncomputable section
open Finset
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Fintype C] (p : Profile V C)

/-- H 1 is nI - d, and H (-1) is its transpose. -/
def H (s : ℝ) (x : C → ℝ) (i : C) := n p*x i - s*∑ j, diff p i j*x j

theorem skew (x y : C → ℝ) :
    (∑ i, x i * ∑ j, diff p i j * y j) = -∑ i, y i * ∑ j, diff p i j * x j := by
  simp only [mul_sum,← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [diff_flip p i j]
  ring

theorem energy (s : ℝ) (x : C → ℝ) :
    ∑ i, x i * H p s x i = n p * ∑ i, (x i)^2 := by
  have zero : ∑ i, x i * ∑ j, diff p i j * x j = 0 := by linarith [skew p x x]
  simp only [H,mul_sub,mul_left_comm _ s,mul_left_comm _ (n p),sum_sub_distrib,
    ← mul_sum,zero,sq,mul_zero,sub_zero]

theorem transpose (s : ℝ) (x y : C → ℝ) :
    ∑ i, x i * H p s y i = ∑ j, y j * H p (-s) x j := by
  simp only [H,mul_sub,mul_left_comm _ s,mul_left_comm _ (-s),mul_left_comm _ (n p),
    sum_sub_distrib,← mul_sum]
  rw [skew p x y]
  simp only [mul_neg,neg_mul,mul_comm (x _) (y _)]

def system (s : ℝ) : (C → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun := H p s
  map_add' x y := by
    funext i
    simp only [H,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' r x := by
    funext i
    simp only [H,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ r,← mul_sum]
    ring

variable [Nonempty V]

theorem invertible (s : ℝ) : Function.Bijective (system p s) := by
  suffices Function.Injective (system p s) from ⟨this,LinearMap.surjective_of_injective this⟩
  intro x y he
  have hz : H p s (x-y) = 0 :=
    (map_sub (system p s) x y).trans (sub_eq_zero.mpr he)
  have h := energy p s (x-y)
  simp only [hz,Pi.zero_apply,mul_zero,sum_const_zero] at h
  have hs := (mul_eq_zero.mp h.symm).resolve_left (npos p).ne'
  apply sub_eq_zero.mp
  funext i
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs i (mem_univ _))

def inverse (s : ℝ) := (LinearEquiv.ofBijective (system p s) (invertible p s)).symm

theorem apply_inverse (s : ℝ) (f : C → ℝ) : H p s (inverse p s f) = f :=
  (LinearEquiv.ofBijective (system p s) (invertible p s)).apply_symm_apply f

variable [Nonempty C]

theorem normalizer_pos (s : ℝ) : 0 < ∑ i, inverse p s 1 i := by
  have h := energy p s (inverse p s 1)
  simp only [apply_inverse,Pi.one_apply,mul_one] at h
  rw [h]
  apply mul_pos (npos p)
  by_contra! hn
  have hz := le_antisymm hn (sum_nonneg fun _ _ => sq_nonneg _)
  have he : inverse p s 1 = 0 := by
    funext i
    exact sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz i (mem_univ _))
  exact one_ne_zero ((inverse p s).injective (he.trans (map_zero _).symm))

def shift (s : ℝ) (f : C → ℝ) :=
  (1-∑ i, inverse p s f i) / ∑ i, inverse p s 1 i

def solution (s : ℝ) (f : C → ℝ) (c : ℝ) :=
  inverse p s (f + c • (1 : C → ℝ))

theorem solution_total (s : ℝ) (f : C → ℝ) (c : ℝ) :
    (∑ i, solution p s f c i) = 1 ↔ c = shift p s f := by
  simp only [solution,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_add_distrib,← mul_sum,shift]
  rw [eq_div_iff (normalizer_pos p s).ne']
  constructor <;> intro h <;> linarith

theorem solve_unique (s : ℝ) (f : C → ℝ) {x : C → ℝ} {c : ℝ}
    (hx : ∑ i, x i = 1) (he : ∀ i, H p s x i = f i + c) :
    x = solution p s f (shift p s f) ∧ c = shift p s f := by
  have hv : x = solution p s f c := by
    apply (invertible p s).1
    change H p s x = H p s (inverse p s _)
    rw [apply_inverse]
    funext i
    simpa only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using he i
  rw [hv] at hx
  have hc := (solution_total p s f c).mp hx
  exact ⟨hc ▸ hv,hc⟩

def rhs (D : ℝ) (i : C) := firsts p i - (D-2)*miss p i
def phi (D : ℝ) := shift p 1 (rhs p D)
def equalizer (D : ℝ) := solution p 1 (rhs p D) (phi p D)
def price := shift p (-1) 0
def weight := solution p (-1) 0 (price p)

theorem eq_total (D : ℝ) : ∑ i, equalizer p D i = 1 :=
  (solution_total p 1 (rhs p D) _).mpr rfl
omit [Nonempty C] in
theorem eq_row (D : ℝ) (i : C) : H p 1 (equalizer p D) i = rhs p D i + phi p D := by
  rw [equalizer,solution,apply_inverse]; simp
theorem weight_total : ∑ i, weight p i = 1 :=
  (solution_total p (-1) 0 _).mpr rfl
omit [Nonempty C] in
theorem weight_row (i : C) : H p (-1) (weight p) i = price p := by
  rw [weight,solution,apply_inverse]; simp

theorem weight_unique {x : C → ℝ} {c : ℝ}
    (hx : ∑ i, x i = 1) (he : ∀ i, H p (-1) x i = c) : x = weight p ∧ c = price p :=
  solve_unique p (-1) 0 hx (by simpa using he)

omit [Nonempty C] [Nonempty V] in
theorem A_eq (D : ℝ) {x : C → ℝ} (hx : ∑ i, x i = 1) (i : C) :
    A p D x i = H p 1 x i - rhs p D i := by
  classical
  have h (j : C) :
      2*(x j*wins p i j) = diff p i j*x j + n p*x j - (if j=i then n p*x j else 0) := by
    by_cases hij : j = i
    · simp [hij]
    rw [ite_eq_right hij,diff]
    linarith only [congrArg (fun t : ℝ => t*x j) (wins_pair p i j (Ne.symm hij))]
  have he := sum_congr (s₂ := univ) rfl (fun j _ => h j)
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,hx] at he
  unfold A H rhs miss
  linarith

theorem common (D : ℝ) (i : C) : A p D (equalizer p D) i = phi p D := by
  rw [A_eq p D (eq_total p D),eq_row,add_sub_cancel_left]

theorem unique {D z : ℝ} {x : C → ℝ} (hx : ∑ i, x i = 1)
    (h : ∀ i, A p D x i = z) : x = equalizer p D ∧ z = phi p D := by
  exact solve_unique p 1 (rhs p D) hx fun i => by linarith [A_eq p D hx i,h i]

theorem price_eq : price p = n p * ∑ i, (weight p i)^2 := by
  have h := energy p (-1) (weight p)
  rwa [show (∑ i, weight p i * H p (-1) (weight p) i) = price p by
    simp only [weight_row,← sum_mul,weight_total,one_mul]] at h

omit [Nonempty C] in
theorem weighted (D : ℝ) {x : C → ℝ} (hx : ∑ i, x i = 1) :
    ∑ i, weight p i * A p D x i = price p - ∑ i, weight p i * rhs p D i := by
  simp only [A_eq p D hx,mul_sub,sum_sub_distrib]
  rw [transpose]
  simp only [weight_row,← sum_mul,hx,one_mul]

theorem price_formula (D : ℝ) :
    phi p D = price p - ∑ i, weight p i * rhs p D i := by
  have h := weighted p D (eq_total p D)
  simpa only [common,← sum_mul,weight_total,one_mul] using h

theorem weighted_phi (D : ℝ) {x : C → ℝ} (hx : ∑ i, x i = 1) :
    ∑ i, weight p i * A p D x i = phi p D := (weighted p D hx).trans (price_formula p D).symm

end Voting.Tri
