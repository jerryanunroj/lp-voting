import Voting.Equalizer

/-! Section 7.2. Row weights are signed a priori. A nonpositive common margin forces
strict positivity on the interval in the three-candidate test. -/
noncomputable section
open Finset
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C) {D : ℝ}

def topPrice := ∑ i, weight p i * firsts p i
def slope := ∑ i, weight p i * miss p i

theorem slope_eq : slope p = n p - topPrice p := by
  simp only [slope,miss,mul_sub,sum_sub_distrib,← sum_mul,weight_total,one_mul,topPrice]

theorem affine (D : ℝ) :
    phi p D = price p - topPrice p + (D-2)*slope p := by
  rw [price_formula]
  simp only [rhs,mul_sub,mul_left_comm _ (D-2),sum_sub_distrib,← mul_sum,topPrice,slope]
  ring

theorem at_two (D : ℝ) : phi p D = phi p 2 + (D-2)*slope p := by
  rw [affine,affine p 2]
  ring

theorem weight_bound (hc : Fintype.card C = 3) (hl : 1 ≤ D) (hu : D ≤ 3)
    (hp : phi p D ≤ 0) (a : C) : weight p a ≤ 1 := by
  obtain ⟨i,hi,hm⟩ := exists_max_image univ (weight p) univ_nonempty
  apply (hm a (mem_univ _)).trans
  have h1 : topPrice p ≤ weight p i*n p := by
    have h := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_right (hm j (mem_univ _)) (firsts_nn p j))
    rwa [← mul_sum,sum_firsts p hc] at h
  have h2 : n p*(weight p i)^2 ≤ price p := by
    rw [price_eq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => weight p j ^ 2)
      (fun _ _ => sq_nonneg _) hi) (npos p).le
  rw [affine,slope_eq] at hp
  by_contra! h
  have h3 := mul_pos (npos p)
    (mul_pos (sub_pos.mpr h) (show 0 < weight p i+2-D by linarith))
  linarith only [h3,hp,h2,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hl)]

omit [Nonempty V] [Nonempty C] [Fintype C] in
theorem diff_first {a b : C} (h : a ≠ b) : diff p a b ≤ n p-2*firsts p b := by
  unfold diff
  linarith [wins_pair p a b h,firsts_le p b a h.symm]

theorem price_bound (hc : Fintype.card C = 3) (hl : 1 ≤ D) (hu : D ≤ 3)
    (hp : phi p D ≤ 0) {a : C} (ha : weight p a ≤ 0) :
    n p/2 ≤ price p ∧ price p ≤ n p - 2*topPrice p := by
  obtain ⟨b,c,d⟩ := rivals hc a
  have ht := weight_total p
  rw [d.sum] at ht
  have hb : 0 ≤ weight p b := by linarith [weight_bound p hc hl hu hp c]
  have hc' : 0 ≤ weight p c := by linarith [weight_bound p hc hl hu hp b]
  constructor
  · have h : 1/2 ≤ weight p a^2+weight p b^2+weight p c^2 := by
      have hx : 1 ≤ (weight p b+weight p c)^2 := by nlinarith
      linarith [sq_nonneg (weight p a),sq_nonneg (weight p b-weight p c)]
    rw [price_eq,d.sum]
    linarith only [mul_le_mul_of_nonneg_left h (npos p).le]
  · rw [← weight_row p a,topPrice,d.sum,H,d.sum,diff_self]
    linarith only [mul_le_mul_of_nonneg_right (diff_first p d.ab) hb,
      mul_le_mul_of_nonneg_right (diff_first p d.ac) hc',
      mul_nonpos_of_nonpos_of_nonneg ha (firsts_nn p a),
      congrArg (fun t : ℝ => n p*t) ht]

theorem weight_pos (hc : Fintype.card C = 3) (hl : 9/5 ≤ D) (hu : D ≤ 3)
    (hp : phi p D ≤ 0) (a : C) : 0 < weight p a := by
  by_contra! ha
  obtain ⟨h1,h2⟩ := price_bound p hc (by linarith) hu hp ha
  have h3 : topPrice p ≤ n p/4 := by linarith
  rw [affine,slope_eq] at hp
  linarith only [hp,h1,mul_le_mul_of_nonneg_left h3 (show 0 ≤ D-1 by linarith),
    mul_le_mul_of_nonneg_right hl (npos p).le,npos p]

theorem slope_bounds (hc : Fintype.card C = 3) (h : ∀ i, 0 < weight p i) :
    0 < slope p ∧ slope p ≤ n p := by
  constructor
  · have hs : 0 < ∑ i, miss p i := by
      simp only [miss,sum_sub_distrib,sum_const,card_univ,hc,sum_firsts p hc,nsmul_eq_mul]
      push_cast
      linarith [npos p]
    have hx : ∃ i, 0 < miss p i := by
      by_contra! hn
      exact hs.not_ge (sum_nonpos (fun i _ => hn i))
    obtain ⟨i,hi⟩ := hx
    exact sum_pos' (fun j _ => mul_nonneg (h j).le (miss_nn p j))
      ⟨i,mem_univ _,mul_pos (h i) hi⟩
  · rw [slope_eq]
    exact sub_le_self _ (sum_nonneg (fun j _ => mul_nonneg (h j).le (firsts_nn p j)))

end Voting.Tri
