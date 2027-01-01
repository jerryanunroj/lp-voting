import Voting.Law
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Order.Field

/-! Finite lotteries, expectations, pushforwards and independent products. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting

def bit (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem bit_of {P : Prop} (hp : P) : bit P = 1 := by simp [bit,hp]
@[simp] theorem bit_not {P : Prop} (hp : ¬P) : bit P = 0 := by simp [bit,hp]
theorem bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
theorem bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_comp (P : Prop) : bit (¬P) = 1 - bit P := by by_cases h : P <;> simp [bit,h]
theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [bit,h]
theorem bit_or (P Q : Prop) (h : P → Q → False) :
    bit (P ∨ Q) = bit P + bit Q := by
  by_cases hp : P
  · simp [bit,hp,show ¬Q from h hp]
  · simp [bit,hp]

structure Lot (α : Type) [Fintype α] where
  w : α → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def voters (α : Type) [Fintype α] [Nonempty α] : Lot α where
  w _ := (Fintype.card α : ℝ)⁻¹
  nn _ := by positivity
  total := by
    have h : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [h]

namespace Lot

theorem eq_of_weights {P Q : Lot α} (h : P.w = Q.w) : P = Q := by
  cases P; cases Q; congr

variable (P : Lot α) (Q : Lot β)

def E (f : α → ℝ) : ℝ := ∑ a, P.w a * f a

theorem congr {f g : α → ℝ} (h : ∀ a, f a = g a) : P.E f = P.E g := congrArg _ (funext h)
theorem mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : P.E f ≤ P.E g :=
  sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (P.nn a))

@[simp] theorem const (c : ℝ) : P.E (fun _ => c) = c := by
  rw [E,← sum_mul,P.total,one_mul]

theorem le {f : α → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : P.E f ≤ c :=
  (P.mono h).trans_eq (P.const _)
theorem ge {f : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ f a) : c ≤ P.E f :=
  (P.const c).symm.le.trans (P.mono h)

theorem add (f g : α → ℝ) : P.E (fun a => f a + g a) = P.E f + P.E g := by
  simp only [E,mul_add,sum_add_distrib]
theorem sub (f g : α → ℝ) : P.E (fun a => f a - g a) = P.E f - P.E g := by
  simp only [E,mul_sub,sum_sub_distrib]
theorem mul (c : ℝ) (f : α → ℝ) : P.E (fun a => c * f a) = c * P.E f := by
  simp only [E,mul_sum,mul_left_comm c]
theorem mul' (f : α → ℝ) (c : ℝ) : P.E (fun a => f a * c) = P.E f * c := by
  simp only [E,sum_mul,mul_assoc]
theorem div (f : α → ℝ) (c : ℝ) : P.E (fun a => f a / c) = P.E f / c := by
  simp only [div_eq_mul_inv,P.mul']

omit [Fintype β] in
theorem sum (s : Finset β) (f : α → β → ℝ) :
    P.E (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, P.E (fun a => f a b) := by
  simp only [E,mul_sum]
  rw [sum_comm]

theorem swap (f : α → β → ℝ) :
    P.E (fun a => Q.E (fun b => f a b)) = Q.E (fun b => P.E (fun a => f a b)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

def law : Law α where
  pr A := P.E (fun a => bit (A a))
  all := by simp [bit]
  nonneg A := P.ge fun _ => bit_nn _
  add A B h := (P.congr fun a => bit_or _ _ (h a)).trans (P.add _ _)

theorem prob (A : α → Prop) : P.law A = P.E (fun a => bit (A a)) := rfl
theorem markov {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (c : ℝ) :
    c * P.law (fun a => c < f a) ≤ P.E f := by
  rw [prob,← mul]
  apply P.mono
  intro a
  by_cases h : c < f a
  · simpa [bit,h] using h.le
  · simpa [bit,h] using hf a

def push (f : α → β) : Lot β where
  w b := P.law fun a => f a = b
  nn _ := P.law.nonneg _
  total := by
    simp only [prob]
    rw [← P.sum]
    simp [bit]

theorem push_E (f : α → β) (g : β → ℝ) :
    (P.push f).E g = P.E (fun a => g (f a)) := by
  change ∑ b, (P.E (fun a => bit (f a = b))) * g b = _
  simp only [← P.mul']
  rw [← P.sum]
  simp [bit]

def point (a : α) : Lot α where
  w b := bit (a=b)
  nn _ := bit_nn _
  total := by simp [bit]

@[simp] theorem point_E (a : α) (f : α → ℝ) : (point a).E f = f a := by
  simp [point,E,bit]

def prod : Lot (α × β) where
  w x := P.w x.1 * Q.w x.2
  nn x := mul_nonneg (P.nn _) (Q.nn _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,Q.total,P.total]

theorem prod_E (f : α × β → ℝ) :
    (P.prod Q).E f = P.E (fun a => Q.E (fun b => f (a,b))) := by
  simp only [E,prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

def mix (R : Lot α) (θ : ℝ) (hp : 0 ≤ θ) (hq : θ ≤ 1) : Lot α where
  w a := (1-θ)*P.w a + θ*R.w a
  nn _ := add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (P.nn _)) (mul_nonneg hp (R.nn _))
  total := by rw [sum_add_distrib,← mul_sum,← mul_sum,P.total,R.total]; ring

theorem mix_E (R : Lot α) (θ : ℝ) (hp hq) (f : α → ℝ) :
    (P.mix R θ hp hq).E f = (1-θ)*P.E f + θ*R.E f := by
  simp only [E,mix,add_mul,sum_add_distrib,mul_sum,mul_assoc]
end Lot
end Voting
