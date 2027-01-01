import Voting.Weights
import Mathlib.Algebra.BigOperators.Fin

/-! The compactness argument of Section 3.4 for any positive number
of coordinates. In the voting proof Slices.choose_weights unrolls this
induction for the four lotteries. -/
noncomputable section
open Set
namespace Voting.Slices

/-- If the first nonzero coordinate is negative at each point of a
compact set, one positive vector of weights works at every point. -/
theorem finite_weights {X : Type*} [PseudoMetricSpace X] {n : ℕ} {K : Set X} (hK : IsCompact K)
    (f : Fin (n+1) → X → ℝ) (hc : ∀ i, Continuous (f i))
    (hs : ∀ x ∈ K, ∃ i, f i x < 0 ∧ ∀ j, j < i → f j x = 0) :
    ∃ w : Fin (n+1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ x ∈ K, ∑ i, w i * f i x < 0 := by
  induction n generalizing K with
  | zero =>
    refine ⟨fun _ => 1,fun _ => one_pos,by simp,?_⟩
    intro x hx
    obtain ⟨i,hi,_⟩ := hs x hx
    simpa [Fin.eq_zero i] using hi
  | succ n ih =>
    let K' := K ∩ {x | f 0 x = 0}
    have hk : IsCompact K' := hK.inter_right (isClosed_eq (hc 0) continuous_const)
    have hh (x) (hx : x ∈ K') :
        ∃ i : Fin (n+1), f i.succ x < 0 ∧ ∀ j : Fin (n+1), j < i → f j.succ x = 0 := by
      obtain ⟨i,hi,he⟩ := hs x hx.1
      cases i using Fin.cases with
      | zero => exact (hi.ne hx.2).elim
      | succ i => exact ⟨i,hi,fun j hj => he j.succ (Nat.succ_lt_succ hj)⟩
    obtain ⟨w,hw,ht,hl⟩ := ih hk (fun i => f i.succ) (fun _ => hc _) hh
    let g (x : X) := ∑ i, w i * f i.succ x
    have hg : Continuous g := continuous_finsetSum _ fun i _ => continuous_const.mul (hc i.succ)
    have h0 (x) (hx : x ∈ K) : f 0 x + 1 ≤ 1 := by
      obtain ⟨i,hi,he⟩ := hs x hx
      cases i using Fin.cases with
      | zero => linarith
      | succ i => rw [he 0 (Fin.succ_pos i),zero_add]
    obtain ⟨t,h⟩ := join hK (f := fun x => f 0 x + 1) (g := fun x => g x + 1)
      ((hc 0).add continuous_const) (hg.add (continuous_const (y := 1)))
      h0 (fun x hx he => by
        have h' : g x < 0 := hl x ⟨hx,show f 0 x = 0 from by linarith⟩
        linarith)
    let v := Fin.cons (α := fun _ => ℝ) (1-t.r) (fun i => t.r * w i)
    refine ⟨v,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact sub_pos.mpr t.lt
      | succ i => simpa only [v,Fin.cons_succ] using mul_pos t.pos (hw i)
    · simp only [v,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,ht]
      ring
    · intro x hx
      have he := h x hx
      rw [Fin.sum_univ_succ]
      simp only [v,Fin.cons_zero,Fin.cons_succ,mul_assoc,← Finset.mul_sum]
      change (1-t.r)*f 0 x + t.r*g x < 0
      unfold Fraction.blend at he
      linarith

end Voting.Slices
