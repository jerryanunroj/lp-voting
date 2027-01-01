import Voting.Election
import Voting.Dual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-! Lemma 2 and Appendix B.1. Small committees. The random committee comes from a finite
minimax theorem. Rounding is stated without naming a median: a committee covers a voter if
she objects to it only in favor of candidates for which she objects to the random committee
with probability at least one half. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting

/-- The finite minimax theorem for lotteries, reduced to `balance_zero` by adding
slack moves that can raise any set of coordinates. -/
theorem minimax_lottery {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (M : I → J → ℝ) (c : ℝ) (h : ∀ Q : Lot J, ∃ i, Q.E (M i) ≤ c) :
    ∃ P : Lot I, ∀ j, P.E (fun i => M i j) ≤ c := by
  let B := ∑ i, ∑ j, |M i j - c|
  have hB (i j) : |M i j - c| ≤ B :=
    (single_le_sum (f := fun j => |M i j - c|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ j, |M i j - c|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨P,hP⟩ := balance_zero (I := I × (J → Bool)) (J := J)
    (fun x j => (M x.1 j - c) + B * bit (x.2 j = true)) (by
      intro t
      obtain ⟨i,hi⟩ : ∃ i, ∑ j, max (-t j) 0 * (M i j - c) ≤ 0 := by
        let T := ∑ j, max (-t j) 0
        have hn (j) : 0 ≤ max (-t j) 0 := le_max_right _ _
        rcases (sum_nonneg fun j _ => hn j : 0 ≤ T).eq_or_lt with hT|hT
        · have hz := (sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp hT.symm
          exact ⟨Classical.arbitrary I,(sum_eq_zero fun j hj => by rw [hz j hj,zero_mul]).le⟩
        · obtain ⟨i,hi⟩ := h ⟨fun j => max (-t j) 0 / T,fun j => div_nonneg (hn j) hT.le,
            by rw [← sum_div,div_self hT.ne']⟩
          refine ⟨i,?_⟩
          simp only [Lot.E,div_mul_eq_mul_div] at hi
          rw [← sum_div,div_le_iff₀ hT] at hi
          simp only [mul_sub,sum_sub_distrib]
          rw [← sum_mul]
          linarith
      refine ⟨(i,fun j => decide (0 < t j)),?_⟩
      have hs : ∑ j, -(max (-t j) 0 * (M i j - c)) ≤
          ∑ j, t j * ((M i j - c) + B * bit (decide (0 < t j) = true)) := by
        apply sum_le_sum
        intro j _
        by_cases ht : 0 < t j
        · rw [bit_of (by simpa using ht),max_eq_right (by linarith)]
          have := (abs_le.mp (hB i j)).1
          have := mul_nonneg ht.le (show 0 ≤ (M i j - c) + B by linarith)
          linarith
        · rw [bit_not (by simpa using ht),max_eq_left (by linarith)]
          linarith
      rw [sum_neg_distrib] at hs
      linarith)
  refine ⟨P.push Prod.fst,fun j => ?_⟩
  rw [Lot.push_E]
  have hj := hP j
  rw [Lot.add,Lot.sub,Lot.const,Lot.mul] at hj
  have := mul_nonneg hB0 (P.ge (f := fun x => bit (x.2 j = true)) fun _ => bit_nn _)
  linarith

private theorem Lot.exists_le {A : Type} [Fintype A] (P : Lot A) (f : A → ℝ) :
    ∃ a, f a ≤ P.E f := by
  by_contra! hn
  have hz : ∑ a, P.w a * (f a - P.E f) = 0 := by
    have := P.sub f fun _ => P.E f
    rwa [Lot.const,sub_self] at this
  have hw := (sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (P.nn a) (sub_pos.mpr (hn a)).le).mp hz
  have h1 : ∑ a, P.w a = 0 := sum_eq_zero fun a ha =>
    (mul_eq_zero.mp (hw a ha)).resolve_right (sub_pos.mpr (hn a)).ne'
  linarith [P.total]

section Draws
variable {C : Type} [Fintype C]

/-- `n` independent draws from `Q`. -/
private def draws (Q : Lot C) (n : ℕ) : Lot (Fin n → C) where
  w x := ∏ i, Q.w (x i)
  nn _ := prod_nonneg fun _ _ => Q.nn _
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) a => Q.w a)]
    simp [Q.total]

private theorem draws_succ (Q : Lot C) (n : ℕ) (f : (Fin (n+1) → C) → ℝ) :
    (draws Q (n+1)).E f = Q.E fun a => (draws Q n).E fun K => f (Fin.cons a K) := by
  simp only [Lot.E,draws]
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => C).sum_comp,Fintype.sum_prod_type]
  simp [Fin.consEquiv,Fin.prod_univ_succ,mul_sum,mul_assoc]

private theorem draws_perm (Q : Lot C) (n : ℕ) (e : Equiv.Perm (Fin n))
    (f : (Fin n → C) → ℝ) :
    (draws Q n).E (fun x => f (x ∘ e)) = (draws Q n).E f := by
  simp only [Lot.E,draws]
  rw [← (Equiv.arrowCongr e (Equiv.refl C)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  · exact e.symm.prod_comp fun i => Q.w (x i)
  · congr 1
    ext i
    simp [Equiv.arrowCongr]

/-- One of `k+1` independent draws is strictly best with probability at most `1/(k+1)`. -/
private theorem first_best (r : C → ℕ) (Q : Lot C) (k : ℕ) :
    Q.E (fun a => (draws Q k).E fun K => bit (∀ i, r a < r (K i))) ≤ 1/((k:ℝ)+1) := by
  let g (i : Fin (k+1)) (x : Fin (k+1) → C) := bit (∀ j, j ≠ i → r (x i) < r (x j))
  have hz : (draws Q (k+1)).E (g 0) =
      Q.E (fun a => (draws Q k).E fun K => bit (∀ i, r a < r (K i))) := by
    rw [draws_succ]
    simp [g,Fin.forall_fin_succ]
  have hi (i) : (draws Q (k+1)).E (g i) = (draws Q (k+1)).E (g 0) := by
    rw [← draws_perm Q (k+1) (Equiv.swap 0 i) (g 0)]
    apply Lot.congr
    intro x
    refine congrArg bit (propext ?_)
    simp only [Function.comp,Equiv.swap_apply_left]
    rw [← (Equiv.swap 0 i).forall_congr_right (q := fun j => j ≠ i → r (x i) < r (x j))]
    refine forall_congr' fun j => ?_
    rw [Ne,Ne,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]
  have hs : ∑ i, (draws Q (k+1)).E (g i) ≤ 1 := by
    rw [← Lot.sum]
    apply Lot.le
    intro x
    by_cases hx : ∃ i, ∀ j, j ≠ i → r (x i) < r (x j)
    · obtain ⟨i,hx⟩ := hx
      rw [sum_eq_single i]
      · exact bit_le _
      · intro b _ hb
        exact bit_not fun h => lt_asymm (hx b hb) (h i hb.symm)
      · simp
    · push Not at hx
      refine (sum_eq_zero fun i _ => bit_not ?_).le.trans zero_le_one
      push Not
      exact hx i
  simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [← hz,le_div_iff₀ (by positivity)]
  push_cast at hs
  linarith
end Draws

variable {V C : Type} [Fintype V] [Fintype C] (p : Profile V C) (W : Lot V)

omit [Fintype V] [Fintype C] in
private theorem objects_members {k : ℕ} (K : Fin k → C) (a : C) (v : V) :
    p.Objects (univ.image K) a v ↔ ∀ i, p.rank v a < p.rank v (K i) := by
  simp [Profile.Objects,Profile.pref]

/-- The random committee. A random voter objects to it in favor of any given candidate
with probability at most `1/(k+1)`. -/
theorem random_committee [Nonempty C] (k : ℕ) :
    ∃ R : Lot (Fin k → C), ∀ a,
      R.E (fun K => W.law (p.Objects (univ.image K) a)) ≤ 1/((k:ℝ)+1) := by
  apply minimax_lottery
  intro Q
  obtain ⟨K,hK⟩ := (draws Q k).exists_le fun K => Q.E fun a => W.law (p.Objects (univ.image K) a)
  refine ⟨K,hK.trans ?_⟩
  simp only [Lot.prob,objects_members]
  have he : (draws Q k).E (fun K => Q.E fun a => W.E fun v =>
      bit (∀ i, p.rank v a < p.rank v (K i))) =
      W.E fun v => Q.E fun a => (draws Q k).E fun K =>
        bit (∀ i, p.rank v a < p.rank v (K i)) := by
    rw [Lot.congr _ fun K => Q.swap W _,Lot.swap]
    exact W.congr fun v => Lot.swap _ _ _
  rw [he]
  exact W.le fun v => first_best (p.rank v) Q k

/-- Rounding. Some committee covers at least half of the voters, and few of the covered
voters object to it. -/
theorem round_committee [Nonempty C] (k : ℕ) :
    ∃ (K : Finset C) (A : V → Prop), K.card ≤ k ∧ W.law (fun v => ¬A v) ≤ 1/2 ∧
      ∀ a, W.law (fun v => A v ∧ p.Objects K a v) ≤ 2/((k:ℝ)+1) := by
  obtain ⟨R,hR⟩ := random_committee p W k
  let O (v : V) (a : C) := R.law fun K => p.Objects (univ.image K) a v
  let Cov (K : Fin k → C) (v : V) := ∀ a, p.Objects (univ.image K) a v → 1/2 ≤ O v a
  have hc (v) : R.law (fun K => ¬Cov K v) ≤ 1/2 := by
    by_cases hs : (univ.filter fun a => O v a < 1/2).Nonempty
    · obtain ⟨b,hb,hm⟩ := exists_min_image _ (p.rank v) hs
      refine (R.law.mono fun K hK => ?_).trans (mem_filter.mp hb).2.le
      simp only [Cov] at hK
      push Not at hK
      obtain ⟨a,ha,hl⟩ := hK
      rw [objects_members] at ha ⊢
      exact fun i => (hm a (mem_filter.mpr ⟨mem_univ _,hl⟩)).trans_lt (ha i)
    · have hn (K) : ¬¬Cov K v := not_not.mpr fun a _ => by
        by_contra hl
        exact hs ⟨a,mem_filter.mpr ⟨mem_univ _,not_le.mp hl⟩⟩
      rw [R.law.eq (B := fun _ => False) fun K => iff_false_intro (hn K),Law.none]
      norm_num
  obtain ⟨K,hK⟩ := R.exists_le fun K => W.law fun v => ¬Cov K v
  refine ⟨univ.image K,Cov K,card_image_le.trans (by simp),hK.trans ?_,fun a => ?_⟩
  · simp only [Lot.prob]
    rw [Lot.swap]
    exact W.le hc
  · have hm : W.law (fun v => Cov K v ∧ p.Objects (univ.image K) a v) ≤
        W.E fun v => 2 * O v a := by
      rw [Lot.prob]
      apply Lot.mono
      intro v
      by_cases h : Cov K v ∧ p.Objects (univ.image K) a v
      · rw [bit_of h]
        linarith [h.1 a h.2]
      · rw [bit_not h]
        exact mul_nonneg zero_le_two (R.law.nonneg _)
    refine hm.trans ?_
    have hs : W.E (fun v => O v a) = R.E fun K => W.law (p.Objects (univ.image K) a) :=
      W.swap R fun v K => bit (p.Objects (univ.image K) a v)
    rw [Lot.mul,hs]
    calc 2 * _ ≤ 2 * (1/((k:ℝ)+1)) := mul_le_mul_of_nonneg_left (hR a) zero_le_two
      _ = _ := by ring

/-- The lottery `W` conditioned on an event of positive probability. -/
private def Lot.given (U : V → Prop) (h : 0 < W.law U) : Lot V where
  w v := W.w v * bit (U v) / W.law U
  nn v := div_nonneg (mul_nonneg (W.nn v) (bit_nn _)) h.le
  total := by rw [← sum_div]; exact div_self h.ne'

private theorem Lot.given_law (U A : V → Prop) (h : 0 < W.law U) :
    W.law (fun v => U v ∧ A v) = W.law U * (W.given U h).law A := by
  simp only [Lot.prob,Lot.E,Lot.given,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [bit_and]
  have : W.law U ≠ 0 := h.ne'
  simp only [Lot.prob,Lot.E] at this
  field_simp

/-- After `l` rounds. In each round the uncovered voters form the next group. -/
theorem rounds_committee [Nonempty C] (k l : ℕ) (W : Lot V) :
    ∃ K : Finset C, K.card ≤ k*l ∧
      ∀ a, W.law (p.Objects K a) ≤ 4/((k:ℝ)+1) + (1/2)^l := by
  have hk : (0:ℝ) ≤ 4/((k:ℝ)+1) := by positivity
  induction l generalizing W with
  | zero =>
    refine ⟨∅,by simp,fun a => (W.law.le_one _).trans ?_⟩
    rw [pow_zero]
    linarith
  | succ l ih =>
    obtain ⟨K,A,hc,hu,ho⟩ := round_committee p W k
    have he : 2/((k:ℝ)+1) = 4/((k:ℝ)+1)/2 := by ring
    have hp : (0:ℝ) < (1/2)^l := by positivity
    rcases (W.law.nonneg fun v => ¬A v).eq_or_lt with hz|hz
    · refine ⟨K,hc.trans (Nat.le_mul_of_pos_right k l.succ_pos),fun a => ?_⟩
      have := W.law.cover (C := p.Objects K a) (A := fun v => A v ∧ p.Objects K a v)
        (B := fun v => ¬A v) fun v h => or_iff_not_imp_right.mpr fun hn => ⟨not_not.mp hn,h⟩
      have := ho a
      rw [pow_succ]
      linarith
    · obtain ⟨K',hc',ho'⟩ := ih (W.given _ hz)
      refine ⟨K ∪ K',(card_union_le _ _).trans ?_,fun a => ?_⟩
      · rw [Nat.mul_succ]
        omega
      · have h1 := W.law.cover (C := p.Objects (K ∪ K') a)
          (A := fun v => A v ∧ p.Objects K a v) (B := fun v => ¬A v ∧ p.Objects K' a v) (by
            intro v h
            by_cases hv : A v
            · exact .inl ⟨hv,fun c hc => h c (mem_union_left _ hc)⟩
            · exact .inr ⟨hv,fun c hc => h c (mem_union_right _ hc)⟩)
        rw [W.given_law _ _ hz] at h1
        have h2 := mul_le_mul hu (ho' a) (Law.nonneg _ _) (by norm_num)
        have := ho a
        rw [pow_succ]
        linarith

/-- Lemma 2. The size of the committee is bounded in terms of `ε` alone. -/
theorem small_committee {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ M : ℕ, ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
      (p : Profile V C), ∃ K : Finset C, K.Nonempty ∧ K.card ≤ M ∧
        ∀ a, (voters V).law (p.Objects K a) < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/ε)
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (half_pos h0) (by norm_num : (1/2:ℝ) < 1)
  refine ⟨k*l,fun V C _ _ _ _ p => ?_⟩
  obtain ⟨K,hc,ho⟩ := rounds_committee p k l (voters V)
  have hb : 4/((k:ℝ)+1) < ε/2 := by
    rw [div_lt_iff₀ h0] at hk
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hK (a) : (voters V).law (p.Objects K a) < ε := by linarith [ho a]
  refine ⟨K,ne_empty_iff_nonempty.mp ?_,hc,hK⟩
  rintro rfl
  have he : (voters V).law (p.Objects ∅ (Classical.arbitrary C)) = 1 :=
    (Law.eq _ fun v => by simp [Profile.Objects]).trans (voters V).law.all
  linarith [hK (Classical.arbitrary C)]

end Voting
