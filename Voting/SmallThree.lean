import Voting.SixCut

/-! Appendix F.1. Pair excess first places with excess last places. With three labels
there is only one further sign to consider after choosing an excess pair. -/
noncomputable section
open Finset
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C) {a b c : C}

def AllFirst := ∀ a, 0 < firsts p a
def Matched := ∀ a, firsts p a = lasts p a

theorem two_favorites (hc : Fintype.card C = 3) (h : ¬AllFirst p) :
    ∃ P, General (binary (Fintype.card V)) p P := by
  unfold AllFirst at h
  push Not at h
  obtain ⟨c,hc'⟩ := h
  obtain ⟨a,b,d⟩ := rivals hc c
  have hh (i) : ¬ first p c i := fun he => hc'.not_gt (cnt_pos.mpr ⟨i,he⟩)
  have hf (i) : first p a i ∨ first p b i := by
    obtain ⟨k,_,hk⟩ := exists_min_image univ (p.rank i) univ_nonempty
    have h' : first p k i := fun j => hk _ (mem_univ j)
    rcases d.all k with e|e|e
    · exact False.elim (hh i (e ▸ h'))
    · exact .inl (e ▸ h')
    · exact .inr (e ▸ h')
  exact Two.guarantee (p := p) (A := first p a) (a := a) (b := b)
    (fun _ h => h) (fun i h => (hf i).resolve_left h)

theorem matched_zero (hc : Fintype.card C = 3) (h : Matched p) : phi p 2 = 0 := by
  obtain ⟨a,b,c,d⟩ := triple hc
  have he := d.balance_eq p
  simp only [imb,h a,h b,h c,sub_self,zero_mul,add_zero] at he
  linarith

omit [Nonempty V] [Nonempty C] in
theorem excess_pair (hc : Fintype.card C = 3) (h : ¬Matched p) :
    ∃ a b c, Three a b c ∧ 0 < imb p a ∧ imb p b < 0 := by
  obtain ⟨i,j,k,d⟩ := triple hc
  have ht := d.imbalance p
  have ha : ∃ a, 0 < imb p a := by
    by_contra! h0
    apply h
    intro a
    apply sub_eq_zero.mp
    change imb p a = 0
    rcases d.all a with e|e|e <;> rw [e] <;> linarith [h0 i,h0 j,h0 k]
  have hb : ∃ b, imb p b < 0 := by
    by_contra! h0
    apply h
    intro a
    apply sub_eq_zero.mp
    change imb p a = 0
    rcases d.all a with e|e|e <;> rw [e] <;> linarith [h0 i,h0 j,h0 k]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hh⟩ := complete hc (a := a) (b := b) (by rintro rfl; linarith)
  exact ⟨a,b,c,hh,ha,hb⟩

theorem pair_bound (d : Three a b c) (hc : Fintype.card C = 3) (hn : Fintype.card V ≤ 6)
    (hf : AllFirst p) (ha : 0 < imb p a) (hb : imb p b < 0) :
    2*(equalizer p 2 a-equalizer p 2 b) ≤ 3*phi p 2 := by
  have ht := d.imbalance p
  have hh := d.balance_eq p
  have hab := sub_nonneg.mpr (ordered p hc hn ha hb (hf b))
  rcases lt_trichotomy (imb p c) 0 with h|h|h
  · have hac := sub_nonneg.mpr (ordered p hc hn ha h (hf c))
    linarith only [hh,congrArg (fun t : ℝ => t*equalizer p 2 a) ht,
      mul_nonpos_of_nonpos_of_nonneg (show imb p b + 1 ≤ 0 by linarith [imb_neg p hb]) hab,
      mul_nonpos_of_nonpos_of_nonneg h.le hac]
  · rw [h] at hh ht
    linarith only [hh,congrArg (fun t : ℝ => t*equalizer p 2 b) ht,
      mul_le_mul_of_nonneg_right (imb_pos p ha) hab]
  · have hcb := sub_nonneg.mpr (ordered p hc hn h hb (hf b))
    linarith only [hh,congrArg (fun t : ℝ => t*equalizer p 2 b) ht,
      mul_le_mul_of_nonneg_right (imb_pos p ha) hab,mul_nonneg h.le hcb]

theorem sign_small (hc : Fintype.card C = 3) (hn : Fintype.card V ≤ 6) (hf : AllFirst p) :
    0 ≤ phi p 2 := by
  by_cases h : Matched p
  · exact (matched_zero p hc h).ge
  obtain ⟨a,b,c,d,ha,hb⟩ := excess_pair p hc h
  linarith [pair_bound p d hc hn hf ha hb,ordered p hc hn ha hb (hf b)]

/-- Every profile of at most six voters and three candidates admits a guarantee of two. -/
theorem small_three (hc : Fintype.card C = 3) (hn : Fintype.card V ≤ 6) :
    ∃ P, General 2 p P := by
  by_cases h : AllFirst p
  · exact feasible_of_phi p hc (binary_two _) (sign_small p hc hn h)
  obtain ⟨P,hP⟩ := two_favorites p hc h
  exact ⟨P,hP.enlarge (binary_two _)⟩

theorem matched_lottery (hc : Fintype.card C = 3) (hn : 2 ≤ Fintype.card V)
    (hm : Matched p) : Optimal p 2 ∧ ∃ P : Lot C, General 2 p P ∧ P.w = equalizer p 2 := by
  have hz := matched_zero p hc hm
  obtain ⟨⟨P,hP⟩,hu⟩ := at_crossing p hc hn (binary_two _) (by norm_num) hz
  have h := (root_test p hc hz.le).1
  rw [root,hz,zero_div,sub_zero] at h
  exact ⟨h,P,hP,hu P hP⟩

end Voting.Tri
