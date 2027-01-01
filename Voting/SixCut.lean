import Voting.CycleWeights

/-! Appendix F.1. Why the ordering of the equalizer cannot reverse before seven
voters. Only the integrality of the counts and the cyclic identities
are used, with a separate estimate for a singleton first-place group. -/
noncomputable section
open Finset
open scoped Classical
namespace Voting.Tri
variable {V C : Type} [Fintype V] (p : Profile V C) {a b c : C}

theorem unit_gap {A B : V → Prop} (h : cnt A < cnt B) : cnt A + 1 ≤ cnt B := by
  rw [cnt_nat,cnt_nat,Nat.cast_lt] at h
  rw [cnt_nat,cnt_nat]
  exact_mod_cast Nat.succ_le_of_lt h

theorem first_one (h : 0 < firsts p a) : 1 ≤ firsts p a := by
  unfold firsts at *
  rw [cnt_nat,Nat.cast_pos] at h
  rw [cnt_nat]; exact_mod_cast h

theorem first_two (h : 1 < firsts p a) : 2 ≤ firsts p a := by
  unfold firsts at *
  rw [cnt_nat] at h ⊢
  exact_mod_cast (show 2 ≤ (univ.filter (first p a)).card by
    have : 1 < (univ.filter (first p a)).card := by exact_mod_cast h
    omega)

theorem imb_pos (h : 0 < imb p a) : 1 ≤ imb p a := by
  have h1 := unit_gap (sub_pos.mp h : lasts p a < firsts p a)
  change lasts p a+1 ≤ firsts p a at h1
  unfold imb
  linarith

theorem imb_neg (h : imb p a < 0) : imb p a ≤ -1 := by
  have h1 := unit_gap (sub_neg.mp h : firsts p a < lasts p a)
  change firsts p a+1 ≤ lasts p a at h1
  unfold imb
  linarith

theorem singleton_last (h : firsts p a = 1) (ha : 0 < imb p a) : lasts p a = 0 := by
  have hh := imb_pos p ha
  unfold imb at hh
  linarith [lasts_nn p a]

theorem score_low (ha : 0 < imb p a) : 5 - n p ≤ score p a := by
  have ht : 0 < firsts p a := (lasts_nn p a).trans_lt (sub_pos.mp ha)
  unfold score
  linarith [first_one p ht,imb_pos p ha]

theorem score_high (h : a ≠ b) (hb : imb p b < 0) : score p b ≤ (n p-7)/2 := by
  have hh := imb_neg p hb
  have h2 := first_last p b a h.symm
  unfold score imb at *
  linarith

theorem positive_numerator (d : Three a b c) (hn : n p ≤ 5) (ha : 0 < imb p a)
    (hb : imb p b < 0) (ht : 0 < firsts p b) :
    1 ≤ cyclic p a b c * score p a - cyclic p a c b * score p b := by
  have hx := cyclic_nn p a b c
  have hy := cyclic_nn p a c b
  have h1 : 0 ≤ score p a := by linarith [score_low p ha]
  have h2 : score p b ≤ -1 := by linarith [score_high p d.ab hb]
  have h3 := mul_le_mul_of_nonneg_left h2 hy
  have hp : 1 ≤ firsts p a := first_one p ((lasts_nn p a).trans_lt (sub_pos.mp ha))
  rcases hp.eq_or_lt with he|he
  · have hs := d.reverse_support p (singleton_last p he.symm ha)
    linarith [first_one p ht,mul_nonneg hx h1]
  · have hh : 1 ≤ score p a := by
      unfold score
      linarith [first_two p he,imb_pos p ha]
    linarith [mul_le_mul_of_nonneg_left hh hx,d.total p,first_last p a b d.ab,lasts_nn p a]

theorem nonneg_numerator (d : Three a b c) (hn : Fintype.card V ≤ 6)
    (ha : 0 < imb p a) (hb : imb p b < 0) (ht : 0 < firsts p b) :
    0 ≤ cyclic p a b c * score p a - cyclic p a c b * score p b := by
  by_cases hn' : Fintype.card V ≤ 5
  · have h : n p ≤ 5 := by unfold n; exact_mod_cast hn'
    exact zero_le_one.trans (positive_numerator p d h ha hb ht)
  have h6 : n p = 6 := by unfold n; exact_mod_cast (show Fintype.card V = 6 by omega)
  have hx := cyclic_nn p a b c
  have hy := cyclic_nn p a c b
  have h2 : score p b < 0 := by linarith [score_high p d.ab hb]
  by_cases he : 0 ≤ score p a
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hy h2.le).trans (mul_nonneg hx he))
  have hp : 1 ≤ firsts p a := first_one p ((lasts_nn p a).trans_lt (sub_pos.mp ha))
  have heq : firsts p a = 1 := by
    apply le_antisymm _ hp
    by_contra! h
    unfold score at he
    linarith [first_two p h,imb_pos p ha]
  have hs := d.reverse_support p (singleton_last p heq ha)
  have h3 : firsts p b ≤ 2 := by
    have h0 := imb_neg p hb
    unfold imb at h0
    have h : 2*firsts p b + 1 ≤ 6 := by linarith [first_last p b a d.ab.symm]
    unfold firsts at *
    rw [cnt_nat] at h ⊢
    have hh : 2*(univ.filter (first p b)).card + 1 ≤ 6 := by exact_mod_cast h
    exact_mod_cast (show (univ.filter (first p b)).card ≤ 2 by omega)
  have h4 : score p b ≤ 3*firsts p b-8 := by unfold score; linarith [imb_neg p hb]
  have h5 : -1 ≤ score p a := by linarith [score_low p ha]
  have h6' := first_one p ht
  linarith only [mul_le_mul_of_nonneg_left h5 hx,
    mul_le_mul_of_nonneg_left h4 hy,
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 9-3*firsts p b by linarith),
    mul_nonneg (sub_nonneg.mpr h6') (sub_nonneg.mpr h3),d.total p,h6]

variable [Fintype C] [Nonempty V] [Nonempty C]

theorem ordered (hc : Fintype.card C = 3) (hn : Fintype.card V ≤ 6)
    (ha : 0 < imb p a) (hb : imb p b < 0) (ht : 0 < firsts p b) :
    equalizer p 2 b ≤ equalizer p 2 a := by
  have hab : a ≠ b := by rintro rfl; linarith
  obtain ⟨c,d⟩ := complete hc hab
  have h := nonneg_numerator p d hn ha hb ht
  rw [← d.compare p] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (d.den_pos p))

end Voting.Tri
