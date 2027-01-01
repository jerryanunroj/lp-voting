import Voting.MaxMargin
import Voting.Boundary

/-! Section 7.2. The closest binary split precludes two negative margins at the
same candidate. A proper nonempty set of binding first-place tests
can be improved by voting on that restriction. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C)
    {D : ℝ}

omit [Fintype C] in
theorem last_binary (hD : binary (Fintype.card V) ≤ D) (a : C) :
    n p ^ 2 ≤ D*(lasts p a ^ 2+live p a ^ 2) := by
  have hn := npos p
  have eq : lasts p a / n p * (Fintype.card V:ℝ) = ((univ.filter (last p a)).card:ℝ) := by
    rw [← cnt_nat]
    exact div_mul_cancel₀ _ hn.ne'
  have he := binary_grid Fintype.card_pos eq
  field_simp at he
  unfold live
  exact le_trans (by linarith only [he])
    (mul_le_mul_of_nonneg_right hD (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem A_B_bound (hc : Fintype.card C = 3) (hD : binary (Fintype.card V) ≤ D)
    (P : Lot C) (a : C) : 0 ≤ lasts p a*A p D P.w a + live p a*B p D P.w a := by
  obtain ⟨b,c,d⟩ := rivals hc a
  have hp := P.total
  rw [d.sum] at hp
  have hl : lasts p a ≤ miss p a := by unfold miss; linarith [first_last p a b d.ab]
  have hd : 0 ≤ D-1 := sub_nonneg.mpr ((binary_one Fintype.card_pos).trans hD)
  have hm : ∑ i, P.w i * wins p a i ≤ (1-P.w a)*live p a := by
    rw [d.sum,wins_self]
    linarith [mul_le_mul_of_nonneg_left (wins_live p a b) (P.nn b),
      mul_le_mul_of_nonneg_left (wins_live p a c) (P.nn c),
      congrArg (fun t : ℝ => t*live p a) hp]
  have hh := last_binary p hD a
  have h0 : (lasts p a+live p a)^2 = n p^2 := by unfold live; ring
  unfold A B
  linarith only [hh,h0,mul_le_mul_of_nonneg_left hm (lasts_nn p a),
    mul_le_mul_of_nonneg_left hl (mul_nonneg (lasts_nn p a) hd)]

theorem not_both (hc : Fintype.card C = 3) (hD : binary (Fintype.card V) ≤ D)
    (P : Lot C) (a : C) (ha : A p D P.w a < 0) (hb : B p D P.w a < 0) : False := by
  have h := A_B_bound p hc hD P a
  have h0 := lasts_nn p a
  have h1 := live_nn p a
  rcases h0.eq_or_lt with he|he
  · have hp : 0 < live p a := by unfold live; rw [← he,sub_zero]; exact npos p
    rw [← he,zero_mul,zero_add] at h
    exact (mul_neg_of_pos_of_neg hp hb).not_ge h
  · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg he ha)
      (mul_nonpos_of_nonneg_of_nonpos h1 hb.le)).not_ge h

theorem repair_first (hD : binary (Fintype.card V) ≤ D)
    (s : Finset C) (hs : s.Nonempty) (hc : s.card ≤ 2) :
    ∃ Q : Lot C, (∀ a ∈ s, 0 ≤ A p D Q.w a) ∧ (∀ a ∉ s, 0 ≤ B p D Q.w a) := by
  have : Nonempty s := hs.to_subtype
  have hd := (binary_one (Fintype.card_pos (α := V))).trans hD
  have hc' : Fintype.card s ≤ 2 := by simpa using hc
  obtain ⟨P,hP⟩ := NM.sub hc' (NM.two_met (Fintype.card_pos (α := V)))
    V s (p.restrict s) rfl rfl
  refine ⟨P.push Subtype.val,?_,?_⟩
  · intro a ha
    let i : s := ⟨a,ha⟩
    have h1 := A_test (hP.enlarge hD) i
    have h2 : firsts p a ≤ firsts (p.restrict s) i :=
      cnt_mono fun v hv j => hv j.val
    have hm : miss (p.restrict s) i ≤ miss p a := sub_le_sub_left h2 _
    change 0 ≤ (D-1)*miss p a - 2*(P.push Subtype.val).E (fun j => wins p a j)
    rw [Lot.push_E]
    change 0 ≤ (D-1)*miss (p.restrict s) i - 2*P.E (fun j => wins p a j.val) at h1
    linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hd)]
  · intro a ha
    have hz : (P.push Subtype.val).w a = 0 := by
      have ht (i : s) : i.val ≠ a := fun h => ha (h ▸ i.property)
      simp [Lot.push,Lot.prob,ht]
    rw [B,hz,mul_zero,sub_zero]
    exact mul_nonneg (sub_nonneg.mpr hd) (live_nn p a)

theorem repair_last (hc : Fintype.card C = 3) (hD : binary (Fintype.card V) ≤ D) :
    ∃ Q : Lot C, ∀ a, 0 ≤ B p D Q.w a := by
  have hn := npos p
  let Q : Lot C := {
    w := fun i => live p i / (2*n p)
    nn := fun i => div_nonneg (live_nn p i) (by positivity)
    total := by rw [← sum_div,sum_live p hc,div_self (by positivity)] }
  refine ⟨Q,fun a => ?_⟩
  change 0 ≤ (D-1)*live p a - 2*lasts p a*(live p a/(2*n p))
  rcases (live_nn p a).eq_or_lt with h|h
  · simp [← h]
  have ht : lasts p a + 1 ≤ n p := by
    have he := sub_pos.mp h
    unfold lasts n at *
    rw [cnt_nat] at he ⊢
    exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_lt.mp he))
  have h1 := (binary_floor (Fintype.card_pos (α := V))).trans hD
  have h2 : 1+(1-1/n p) ≤ D := h1
  have h3 : lasts p a ≤ (D-1)*n p := by
    field_simp at h2
    linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_right h3 h.le]

end Voting.Tri
