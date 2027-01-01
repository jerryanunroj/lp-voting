import Voting.Geometry
import Voting.Rounds

/-! Lemma 3, Section 3.5. When the input lottery of an elimination round is tight
against `a`, a path of at most two arcs leads to a candidate at a distance that vanishes
relative to the cost of `a`. -/
noncomputable section
open Filter Topology Set
namespace Voting.Election

variable {e : ℕ → Election} {a b c : Comparators e} {L α β r : ℝ}

/-- `SC(b)/SC(a)`. -/
def factor (e : ℕ → Election) (a b : Comparators e) (k : ℕ) :=
  (e k).x.cost (b k) / (e k).x.cost (a k)

theorem radius_nonneg (e : ℕ → Election) (a b : Comparators e) (k : ℕ) : 0 ≤ radius e a b k :=
  div_nonneg dist_nonneg ((e k).x.nn _)

/-- The input of a round whose arcs have the threshold `r`. In the first round `r = 1/4` and
nothing is assumed about the profiles. In a later round they are `q`-balanced and
`r = (1+4q)/7`, which is the recursion for the thresholds. -/
def Round (e : ℕ → Election) (r : ℝ) : Prop :=
  r = 1/4 ∨ ∃ q, 1/4 ≤ q ∧ q < 1/3 ∧ r = (1+4*q)/7 ∧ ∀ k, (e k).p.balanced q

theorem Round.subseq (h : Round e r) (φ : ℕ → ℕ) : Round (e ∘ φ) r :=
  h.imp_right fun ⟨q,h1,h2,h3,h4⟩ => ⟨q,h1,h2,h3,fun k => h4 (φ k)⟩

/-- Profiles that are `q_t`-balanced are the input of the round with threshold `q_{t+1}`. -/
theorem round_threshold (t : ℕ) (hb : ∀ k, (e k).p.balanced (threshold t)) :
    Round e (threshold (t+1)) := by
  cases t with
  | zero => exact .inl threshold_one
  | succ t => exact .inr ⟨_,quarter_le_threshold t,threshold_lt_third _,threshold_succ t,hb⟩

theorem share_of_arc {k : ℕ} (h : (e k).p.arc r (a k) (b k)) : 1 - r < share e a b k :=
  h.2.trans_eq (Law.eq _ fun v => ((e k).p.flip h.1 v).symm)

namespace Tight
variable (h : Tight e a L)
include h

/-- An arc from a tight comparator cannot lead to a distant candidate. -/
theorem no_far_arc (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β) (hL : 1/2 < L) (hL' : L ≤ 1)
    (hr : Round e r) (hj : Apart e a b) (hw : ∀ k, 1 - r < share e a b k) : False := by
  have hl : 1 - r ≤ limsup (share e a b) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun k => (hw k).le)
      ⟨1,eventually_map.mpr (.of_forall fun k => (voters (e k).V).law.le_one _)⟩
  rcases hr with rfl|⟨q,hq,hq',rfl,hb⟩
  · have hu := h.first hα hs hL hL' hj
    rw [le_div_iff₀ (by linarith)] at hu
    nlinarith
  · exact (h.second hα hs hL hL' hq hq' hb hj).not_ge hl

/-- One arc from a tight comparator. -/
theorem step (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β) (hL : 1/2 < L) (hL' : L ≤ 1)
    (hr : Round e r) (hab : ∀ k, Step ((e k).p.arc r) (a k) (b k)) :
    Tendsto (radius e a b) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => .of_forall fun k => hx.trans_le (radius_nonneg e a b k),
    fun x hx => ?_⟩
  by_contra hn
  obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  refine (h.subseq hφ).no_far_arc (b := fun k => b (φ k)) hα (fun k => hs (φ k)) hL hL'
    (hr.subseq φ) ⟨x,hx,.of_forall fun k => le_of_not_gt (hφ' k)⟩ fun k => ?_
  refine share_of_arc (e := e) ((hab (φ k)).resolve_left fun he => hφ' k ?_)
  rwa [radius,← he,dist_self,zero_div]

/-- Nearby candidates have nearly the same cost. -/
theorem cost_change (hm : Tendsto (radius e a b) atTop (𝓝 0)) :
    Tendsto (factor e a b) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => 1 - radius e a b k) atTop (𝓝 1) := by
    simpa using hm.const_sub 1
  have h2 : Tendsto (fun k => 1 + radius e a b k) atTop (𝓝 1) := by
    simpa using hm.const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · filter_upwards [h.cost] with k hk
    rw [factor,radius,sub_le_comm,sub_div' hk.ne',one_mul]
    have he := (e k).x.step (b k) (a k)
    rw [dist_comm] at he
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  · filter_upwards [h.cost] with k hk
    have hu := div_le_div_of_nonneg_right ((e k).x.step (a k) (b k)) hk.le
    rwa [add_div,div_self hk.ne'] at hu

/-- The same lottery is tight against a comparator of nearly the same cost. -/
theorem next (hc : Tendsto (factor e a b) atTop (𝓝 1)) : Tight e b L := by
  have hb : ∀ᶠ k in atTop, 0 < (e k).x.cost (b k) := by
    filter_upwards [h.cost,hc.eventually_const_lt zero_lt_one] with k hk hf
    simpa only [zero_mul] using (lt_div_iff₀ hk).mp hf
  refine ⟨hb,h.bound,?_⟩
  have hx := h.tight.div hc one_ne_zero
  rw [div_one] at hx
  apply hx.congr'
  filter_upwards [h.cost,hb] with k ha hb'
  change ratio e a k / factor e a b k = ratio e b k
  unfold ratio factor
  field_simp

/-- Lemma 3. The input lottery is tight at `D = 1 + 2L ∈ (2,3]` against `a`, and a path with
at most two arcs of the round leads from `a` through `b` to `c`. -/
theorem move (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β) (hL : 1/2 < L) (hL' : L ≤ 1)
    (hr : Round e r) (hab : ∀ k, Step ((e k).p.arc r) (a k) (b k))
    (hbc : ∀ k, Step ((e k).p.arc r) (b k) (c k)) :
    Tendsto (radius e a c) atTop (𝓝 0) ∧ Tendsto (factor e a c) atTop (𝓝 1) := by
  have ha := h.step hα hs hL hL' hr hab
  have hf := h.cost_change ha
  have h' := h.next hf
  have hb := h'.step hα hs hL hL' hr hbc
  have hc : Tendsto (radius e a c) atTop (𝓝 0) := by
    have hu := ha.add (hb.mul hf)
    rw [zero_mul,add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact .of_forall fun k => radius_nonneg e a c k
    · filter_upwards [h.cost,h'.cost] with k hk hk'
      change radius e a c k ≤ radius e a b k + radius e b c k * factor e a b k
      unfold radius factor
      rw [div_mul_div_cancel₀ hk'.ne',← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hk.le
  exact ⟨hc,h.cost_change hc⟩

/-- Lemma 3 for the first round, on arbitrary profiles. -/
theorem move_first (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β) (hL : 1/2 < L) (hL' : L ≤ 1)
    (hab : ∀ k, Step ((e k).p.arc (1/4)) (a k) (b k))
    (hbc : ∀ k, Step ((e k).p.arc (1/4)) (b k) (c k)) :
    Tendsto (radius e a c) atTop (𝓝 0) ∧ Tendsto (factor e a c) atTop (𝓝 1) :=
  h.move hα hs hL hL' (.inl rfl) hab hbc

/-- Lemma 3 for a later round, on `q_t`-balanced profiles with `t ≥ 1`. -/
theorem move_later (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β) (hL : 1/2 < L) (hL' : L ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) (hb : ∀ k, (e k).p.balanced (threshold t))
    (hab : ∀ k, Step ((e k).p.arc (threshold (t+1))) (a k) (b k))
    (hbc : ∀ k, Step ((e k).p.arc (threshold (t+1))) (b k) (c k)) :
    Tendsto (radius e a c) atTop (𝓝 0) ∧ Tendsto (factor e a c) atTop (𝓝 1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact h.move hα hs hL hL' (round_threshold _ hb) hab hbc

end Tight
end Voting.Election
