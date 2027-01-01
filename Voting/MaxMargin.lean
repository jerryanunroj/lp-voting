import Voting.Six
import Voting.Vanishing

/-! Section 7.2. A lottery maximizing the least margin. A small mixture improving
all currently binding tests would contradict maximality. -/
noncomputable section
open Finset Filter Topology
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Fintype C] (p : Profile V C) (D : ℝ)

def MaxMargin (P : Lot C) (r : ℝ) : Prop :=
  (∀ i, r ≤ A p D P.w i ∧ r ≤ B p D P.w i) ∧
  ∀ Q : Lot C, ¬∀ i, r < A p D Q.w i ∧ r < B p D Q.w i

theorem max_margin [Nonempty C] : ∃ P r, MaxMargin p D P r := by
  let S : Set (C → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 1) ∩ {x | ∑ i, x i = 1}
  have hs : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have mem (P : Lot C) : P.w ∈ S := by
    refine ⟨fun i _ => ⟨P.nn i,?_⟩,P.total⟩
    exact (single_le_sum (fun j _ => P.nn j) (mem_univ i)).trans_eq P.total
  let f (i : C) (x : C → ℝ) := min (A p D x i) (B p D x i)
  have hne : (univ : Finset C).Nonempty := univ_nonempty
  have hf : Continuous (univ.inf' hne f) := by
    refine Continuous.finset_inf' hne fun i _ => ?_
    unfold f A B
    fun_prop
  obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn ⟨_,mem (voters C)⟩ hf.continuousOn
  let P : Lot C := ⟨x,fun i => (hx.1 i (Set.mem_univ i)).1,hx.2⟩
  refine ⟨P,(univ.inf' hne f) x,?_,?_⟩
  · intro i
    rw [Finset.inf'_apply]
    exact le_min_iff.mp (inf'_le (fun j => f j x) (mem_univ i))
  · intro Q h
    have hh : (univ.inf' hne f) x < (univ.inf' hne f) Q.w := by
      rw [Finset.inf'_apply hne f Q.w]
      exact (lt_inf'_iff _).mpr fun i _ => lt_min (h i).1 (h i).2
    exact hh.not_ge (hm (mem Q))

theorem mix_A (P Q : Lot C) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (i : C) :
    A p D (P.mix Q r hr hr').w i = (1-r)*A p D P.w i + r*A p D Q.w i := by
  simp only [A,Lot.mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

theorem mix_B (P Q : Lot C) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (i : C) :
    B p D (P.mix Q r hr hr').w i = (1-r)*B p D P.w i + r*B p D Q.w i := by
  simp only [B,Lot.mix]
  ring

private theorem lift_one {r x y : ℝ} (h : r ≤ x) (he : x = r → r < y) :
    ∀ᶠ k in atTop, r < (1-eta k)*x + eta k*y := by
  rcases h.eq_or_lt with h|h
  · exact .of_forall fun k => by
      subst r; linarith [mul_pos (eta_pos k) (sub_pos.mpr (he rfl))]
  · have ht : Tendsto (fun k => (1-eta k)*x + eta k*y) atTop (𝓝 x) := by
      simpa using ((eta_zero.const_sub 1).mul_const x).add (eta_zero.mul_const y)
    exact ht.eventually_const_lt h

variable {p D}
theorem MaxMargin.no_improvement {P : Lot C} {r : ℝ} (h : MaxMargin p D P r)
    (Q : Lot C) (ha : ∀ i, A p D P.w i = r → r < A p D Q.w i)
    (hb : ∀ i, B p D P.w i = r → r < B p D Q.w i) : False := by
  have hA := eventually_all.mpr (fun i => lift_one (h.1 i).1 (ha i))
  have hB := eventually_all.mpr (fun i => lift_one (h.1 i).2 (hb i))
  obtain ⟨k,hk,ha',hb'⟩ := ((eta_zero.eventually_lt_const one_pos).and (hA.and hB)).exists
  apply h.2 (P.mix Q (eta k) (eta_pos k).le hk.le)
  intro i
  rw [mix_A,mix_B]
  exact ⟨ha' i,hb' i⟩

end Voting.Tri
