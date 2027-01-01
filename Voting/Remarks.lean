import Voting.Claims
import Voting.CycleExample
import Voting.Axis
import Voting.PriceTest
import Voting.Conditional

/-! Smaller statements in the text: a random favorite, committees and the metric certificate for
the Condorcet cycle, deleting a candidate from a lottery, midpoints for the largest-coordinate
distance, the prices behind equation (binary), and the number of farthest locations. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Voting

/-- Section 2.3. The favorite of a uniformly random voter guarantees `3 - 2/n`. -/
theorem random_favorite {V C : Type} [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C)
    {b : V → C} (hb : ∀ v a, p.pref v (b v) a) :
    General (3 - 2/(Fintype.card V : ℝ)) p ((voters V).push b) := by
  intro X _ x a
  rw [Lot.push_E]
  set n : ℝ := (Fintype.card V : ℝ)
  have aux (i : V) :
      x.cost (b i) ≤ x.cost a + (2-2/n) * dist (x.v i) (x.z a) := by
    have h1 (j) : dist (x.v j) (x.z (b i)) ≤ dist (x.v j) (x.z a) +
        (2-2*bit (j=i)) * dist (x.v i) (x.z a) := by
      by_cases he : j=i
      · subst j
        rw [bit_of rfl]
        linarith [x.comp i _ _ (hb i a)]
      · rw [bit_not he]
        linarith [x.comp i _ _ (hb i a),dist_triangle (x.v j) (x.z a) (x.z (b i)),
          dist_triangle (x.z a) (x.v i) (x.z (b i)),dist_comm (x.z a) (x.v i)]
    have he := (voters V).mono h1
    have ht : (voters V).E (fun j => bit (j=i)) = n⁻¹ := by
      simp [voters,Lot.E,bit,n]
    rw [Lot.add,Lot.mul',Lot.sub,Lot.const,Lot.mul,ht,← div_eq_mul_inv] at he
    exact he
  apply ((voters V).mono aux).trans
  rw [Lot.add,Lot.const,Lot.mul]
  change x.cost a + (2-2/n)*x.cost a ≤ (3-2/n)*x.cost a
  linarith

namespace Condorcet
/-- Section 3.3. In the cycle two thirds of the voters object to `{A}` in favor of `C`, and one
third to `{A,B}`. -/
theorem objections : (voters Label).law (profile.Objects {0} 2) = 2/3 ∧
    (voters Label).law (profile.Objects {0,1} 2) = 1/3 := by
  constructor
  · rw [Lot.prob]
    simp [Lot.E,voters,Fin.sum_univ_three,Profile.Objects,Profile.pref,profile,ranks,bit]
    norm_num
  · rw [Lot.prob]
    simp [Lot.E,voters,Fin.sum_univ_three,Profile.Objects,Profile.pref,profile,ranks,bit]

/-- Section 4.1. The labels `(S,C,F)` for the cycle and the comparator `A`, which is `0`. -/
def cert : Label → Label → Lot (Label × Label × Label) := fun v b =>
  let S : Lot (Fin 3) :=
    if v = 0 ∧ b = 1 then
      (Lot.point 1).mix (Lot.point 2) (1/2) (by norm_num) (by norm_num)
    else if v = 0 ∧ b = 2 then Lot.point 2
    else if v = 2 ∧ b = 1 then Lot.point 1
    else Lot.point 0
  S.push fun s => (s,v,0)

/-- Section 4.1. These labels are a metric certificate with `λ = 1/2`. -/
theorem certificate :
    let frequency (f : Label × Label × Label → Label) (j : Label) :=
      (voters Label).E fun v => (voters Label).E fun b => (cert v b).law fun z => f z = j
    (∀ v b z, 0 < (cert v b).w z → profile.pref v b z.1 ∧ profile.pref v z.2.1 z.2.2) ∧
      ∀ j, frequency (fun z => z.1) j + 1/2 * frequency (fun z => z.2.2) j =
          bit (0 = j) + 1/2 * frequency (fun z => z.2.1) j := by
  intro frequency
  constructor
  · intro v b z hz
    obtain ⟨s,c,f⟩ := z
    fin_cases v <;> fin_cases b <;> fin_cases s <;> fin_cases c <;> fin_cases f <;>
      simp [cert,Lot.push,Lot.mix,Lot.point,Lot.prob,Lot.E,Fin.sum_univ_three,bit,Profile.pref,
        profile,ranks] at hz ⊢
  · intro j
    fin_cases j <;>
      simp [frequency,cert,Lot.push,Lot.mix,Lot.point,Lot.prob,Lot.E,Fin.sum_univ_three,bit,
        voters,Fintype.sum_prod_type] <;> norm_num

/-- The cycle without candidate `C`. -/
def pair : Profile Label (Fin 2) where
  rank v c := profile.rank v c.castSucc
  inj v _ _ h := Fin.castSucc_injective _ (profile.inj v h)

/-- Section 3.1. Deleting a candidate from a lottery and rescaling can destroy its guarantee.
The uniform lottery guarantees two on the cycle. Without `C` the uniform lottery on `A` and `B`
guarantees nothing below three. -/
theorem deletion : General 2 profile (voters Label) ∧
    ∀ D : ℝ, 1 ≤ D → General D pair (voters (Fin 2)) → 3 ≤ D := by
  refine ⟨cycle_metric,fun D hD h => ?_⟩
  have hb := (budget_iff (Fintype.card_fin 2) hD).mp h 1
  have e : pair.firstShare (voters Label) 1 = 1/3 := by
    change (voters Label).law (fun v => ∀ c : Fin 2, pair.pref v 1 c) = _
    rw [Lot.prob]
    simp [Lot.E,voters,Fin.sum_univ_three,pair,Profile.pref,profile,ranks,bit,Fin.forall_fin_two]
  have hw : (voters (Fin 2)).w 1 = 1/2 := by simp [voters]
  rw [hw,e] at hb
  linarith
end Condorcet

/-- Section 4.2. For the largest-coordinate distance midpoints are not unique. -/
theorem sup_midpoints : ∃ a c u v : Fin 2 → ℝ, a ≠ c ∧ u ≠ v ∧ dist u a = dist a c / 2 ∧
    dist u c = dist a c / 2 ∧ dist v a = dist a c / 2 ∧ dist v c = dist a c / 2 := by
  refine ⟨![0,0],![2,0],![1,0],![1,1],?_,?_,?_,?_,?_,?_⟩
  · intro h; simpa using congrFun h 0
  · intro h; simpa using congrFun h 1
  all_goals simp [dist_pi_def,Fin.univ_succ,Real.nnDist_eq]
  all_goals norm_num

/-- Section 4.1. If every candidate except `a` has price one, the suffix minimum is one exactly
for the candidates ranked below `a`, and the largest drop is one unless `a` is ranked first.
The price inequality is then equation (binary). -/
theorem unit_prices {V C : Type} [Fintype C] (p : Profile V C) (a : C) (v : V) :
    let t (c : C) := bit (c ≠ a)
    (∀ b, Price.suffix p t v b = bit (¬ p.pref v b a)) ∧
      Price.drop p a t v = bit (¬ ∀ c, p.pref v a c) := by
  intro t
  have h0 (c) : 0 ≤ t c := by unfold t bit; split_ifs <;> norm_num
  have h1 (c) : t c ≤ 1 := by unfold t bit; split_ifs <;> norm_num
  have ha : t a = 0 := bit_not (by simp)
  have hn {c} (h : c ≠ a) : t c = 1 := bit_of h
  constructor
  · intro b
    obtain ⟨hj,hm⟩ := (Price.minimum p t v b).choose_spec
    change t _ = _
    by_cases h : p.pref v b a
    · rw [bit_not (not_not.mpr h)]
      exact le_antisymm ((hm a h).trans_eq ha) (h0 _)
    · rw [bit_of h]
      exact hn fun e => h (e ▸ hj)
  · have hd : p.pref v (Price.pair p a t v).1 (Price.pair p a t v).2 ∧ ∀ i j, p.pref v i j →
        t i - t j ≤ t (Price.pair p a t v).1 - t (Price.pair p a t v).2 :=
      (Price.maximum p a t v).choose_spec
    unfold Price.drop
    generalize Price.pair p a t v = d at hd ⊢
    obtain ⟨x,y⟩ := d
    obtain ⟨hj,hm⟩ := hd
    dsimp only at hj hm ⊢
    by_cases h : ∀ c, p.pref v a c
    · rw [bit_not (not_not.mpr h)]
      have h2 := hm a a (p.self v a)
      refine le_antisymm ?_ (by linarith)
      by_cases hc : x = a
      · rw [hc,ha]; linarith [h0 y]
      · have : y ≠ a := fun e => hc (p.inj v (le_antisymm (e ▸ hj) (h _)))
        rw [hn hc,hn this,sub_self]
    · rw [bit_of h]
      push Not at h
      obtain ⟨c,hc⟩ := h
      have hca : c ≠ a := fun e => hc (e ▸ p.self v a)
      have := hm c a ((p.total v a c).resolve_left hc)
      rw [hn hca,ha] at this
      linarith [h1 x,h0 y]

/-- Section 5.3. At most `1/q` locations have radius one. -/
theorem Limit.top_count (l : Limit) (hq : 0 < l.q) :
    {u | u ∈ l.K ∧ ‖u‖ = 1}.Finite ∧ ({u | u ∈ l.K ∧ ‖u‖ = 1}.ncard : ℝ) ≤ 1/l.q := by
  have hf := l.finite_top hq
  refine ⟨hf,?_⟩
  rw [le_div_iff₀ hq,Set.ncard_eq_toFinset_card _ hf]
  have hd : Set.PairwiseDisjoint (hf.toFinset : Set l.E)
      fun u => {ω | l.v ω = (1/2 : ℝ) • u} := by
    intro u _ w _ huw
    refine Set.disjoint_left.2 fun ω h h' => huw ?_
    exact smul_right_injective l.E (by norm_num : (1/2 : ℝ) ≠ 0) (h.symm.trans h')
  calc _ = ∑ u ∈ hf.toFinset, l.q := by simp
    _ ≤ ∑ u ∈ hf.toFinset, l.μ.real {ω | l.v ω = (1/2 : ℝ) • u} :=
      Finset.sum_le_sum fun u hu => by
        have := hf.mem_toFinset.mp hu
        exact l.midpoint hq this.1 this.2
    _ = _ := (measureReal_biUnion_finset hd fun _ _ => Limit.measurable_half).symm
    _ ≤ 1 := measureReal_le_one

end Voting
