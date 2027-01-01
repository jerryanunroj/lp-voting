import Voting.Tally

/-! Section 7.3. The six rankings contribute to the first and last counts, the
pairwise skew margins and the two orientations of the cycle. -/
noncomputable section
open Finset
namespace Voting.Tri
variable {V C : Type} (p : Profile V C) {a b c : C}

private theorem counts_one (d : Three a b c) (i : V) :
    bit (place p a b c i) + bit (place p a c b i) + bit (place p b a c i) +
      bit (place p b c a i) + bit (place p c a b i) + bit (place p c b a i) = 1 ∧
    bit (first p a i) = bit (place p a b c i) + bit (place p a c b i) ∧
    bit (last p a i) = bit (place p b c a i) + bit (place p c b a i) ∧
    bit (p.pref i a b) = bit (place p a b c i) + bit (place p a c b i) +
      bit (place p c a b i) ∧
    bit (second p a b c i) = bit (place p b a c i) + bit (place p c a b i) := by
  rw [Three.first_iff p a b c d,Three.last_iff p a b c d]
  by_cases h1 : p.pref i a b <;> by_cases h2 : p.pref i b c <;> by_cases h3 : p.pref i a c
  all_goals first
    | exact False.elim (h3 (p.trans h1 h2))
    | exact False.elim (h1 (p.trans h3 ((p.flip d.bc i).mp h2)))
    | norm_num [second,place,bit,← p.flip d.ab,← p.flip d.ac,← p.flip d.bc,h1,h2,h3]

variable [Fintype V]
def cyclic (a b c : C) := votes p a b c + votes p b c a + votes p c a b

theorem cyclic_nn (a b c : C) : 0 ≤ cyclic p a b c :=
  add_nonneg (add_nonneg (cnt_nn _) (cnt_nn _)) (cnt_nn _)

theorem cyclic_rot : cyclic p b c a = cyclic p a b c := by unfold cyclic; ring

namespace Three

theorem total (d : Three a b c) :
    cyclic p a b c + cyclic p a c b = n p := by
  have h := sum_congr (s₂ := univ) rfl fun i _ => (counts_one p d i).1
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  unfold cyclic votes cnt n
  linarith only [h]

theorem fst (d : Three a b c) :
    firsts p a = votes p a b c + votes p a c b := by
  simp only [firsts,cnt,fun i => (counts_one p d i).2.1,sum_add_distrib,votes]

theorem lst (d : Three a b c) :
    lasts p a = votes p b c a + votes p c b a := by
  simp only [lasts,cnt,fun i => (counts_one p d i).2.2.1,sum_add_distrib,votes]

theorem pair (d : Three a b c) :
    wins p a b = votes p a b c + votes p a c b + votes p c a b := by
  rw [wins_eq p a b d.ab]
  simp only [cnt,fun i => (counts_one p d i).2.2.2.1,sum_add_distrib,votes]

theorem mid (d : Three a b c) :
    firsts p a + cnt (second p a b c) + lasts p a = n p := by
  have h := d.total p
  unfold cyclic at h
  have he : cnt (second p a b c) = votes p b a c + votes p c a b := by
    simp only [cnt,fun i => (counts_one p d i).2.2.2.2,sum_add_distrib,votes]
  rw [he,d.fst p,d.lst p]
  linarith

theorem first_total (d : Three a b c) : firsts p a + firsts p b + firsts p c = n p := by
  have h := d.total p
  unfold cyclic at h
  rw [d.fst p,d.rotate.fst p,d.rotate.rotate.fst p]
  linarith
theorem last_total (d : Three a b c) : lasts p a + lasts p b + lasts p c = n p := by
  have h := d.total p
  unfold cyclic at h
  rw [d.lst p,d.rotate.lst p,d.rotate.rotate.lst p]
  linarith

theorem imbalance (d : Three a b c) : imb p a + imb p b + imb p c = 0 := by
  unfold imb
  linarith [d.first_total p,d.last_total p]

theorem row_sum (d : Three a b c) : diff p a b + diff p a c = 2*imb p a := by
  unfold diff imb
  rw [d.pair p,d.flip.pair p,d.swap.pair p,d.swap.flip.pair p,d.fst p,d.lst p]
  ring

theorem cycle_sum (d : Three a b c) :
    diff p a b + diff p b c + diff p c a = cyclic p a b c - cyclic p a c b := by
  unfold diff cyclic
  rw [d.pair p,d.flip.pair p,d.rotate.pair p,d.rotate.flip.pair p,
      d.rotate.rotate.pair p,d.rotate.rotate.flip.pair p]
  ring

theorem cycle_diff (d : Three a b c) :
    3*diff p a b = 2*(imb p a-imb p b) + cyclic p a b c - cyclic p a c b := by
  linarith [d.row_sum p,d.rotate.row_sum p,d.cycle_sum p,diff_flip p a b,diff_flip p a c]

theorem reverse_support (d : Three a b c) (hl : lasts p a = 0) :
    firsts p b ≤ cyclic p a c b := by
  rw [d.rotate.fst p]
  rw [d.lst p] at hl
  unfold cyclic
  have nn (x y z) : 0 ≤ votes p x y z := cnt_nn _
  linarith [nn c b a,nn a c b]

end Three

theorem sum_firsts [Fintype C] (hc : Fintype.card C = 3) : ∑ i, firsts p i = n p := by
  obtain ⟨a,b,c,d⟩ := triple hc
  rw [d.sum,d.first_total p]
theorem sum_lasts [Fintype C] (hc : Fintype.card C = 3) : ∑ i, lasts p i = n p := by
  obtain ⟨a,b,c,d⟩ := triple hc
  rw [d.sum,d.last_total p]
theorem sum_live [Fintype C] (hc : Fintype.card C = 3) : ∑ i, live p i = 2*n p := by
  simp only [live,sum_sub_distrib,sum_const,card_univ,hc,sum_lasts p hc,nsmul_eq_mul]
  push_cast
  ring

end Voting.Tri
