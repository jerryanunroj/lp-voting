import Voting.Kernel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Section 3.3. The thresholds of the elimination rounds, the sets of survivors, and
the path from an arbitrary candidate through the rounds. Round `t` is the step from
`J_{t-1}` to `J_t`. -/
noncomputable section
open Filter Topology
namespace Voting

/-- The thresholds `q_t` of equation (thresholds). The value at `0` is zero, so that `J_t`
is `q_t`-balanced also for `t = 0`. -/
def threshold : ℕ → ℝ
  | 0 => 0
  | 1 => 1/4
  | t+2 => (1 + 4*threshold (t+1))/7

@[simp] theorem threshold_zero : threshold 0 = 0 := by rw [threshold]
@[simp] theorem threshold_one : threshold 1 = 1/4 := by rw [threshold]
theorem threshold_succ (t : ℕ) : threshold (t+2) = (1 + 4*threshold (t+1))/7 := by
  rw [threshold]

/-- The closed form `q_t = 1/3 - (1/12)(4/7)^(t-1)` for `t ≥ 1`. -/
theorem threshold_closed (t : ℕ) : threshold (t+1) = 1/3 - 1/12*(4/7)^t := by
  induction t with
  | zero => norm_num
  | succ t ih => rw [threshold_succ,ih,pow_succ]; ring

theorem quarter_le_threshold (t : ℕ) : 1/4 ≤ threshold (t+1) := by
  rw [threshold_closed]
  have h : (4/7:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem threshold_lt_third (t : ℕ) : threshold t < 1/3 := by
  cases t with
  | zero => norm_num
  | succ t =>
    rw [threshold_closed]
    have h : (0:ℝ) < (4/7)^t := by positivity
    linarith

theorem threshold_mono {s t : ℕ} (h : s ≤ t) : threshold (s+1) ≤ threshold (t+1) := by
  rw [threshold_closed,threshold_closed]
  have h' : (4/7:ℝ)^t ≤ (4/7)^s := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

theorem threshold_reaches {δ : ℝ} (hd : 0 < δ) : ∃ T, 1/3 - δ/48 ≤ threshold T := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ/4 by positivity)
    (show (4/7:ℝ) < 1 by norm_num)
  refine ⟨n+1,?_⟩
  rw [threshold_closed]
  linarith

open Classical in
/-- The number of rounds `T`, the first `t` with `q_t ≥ 1/3 - δ/48`. -/
def rounds {δ : ℝ} (hd : 0 < δ) : ℕ := Nat.find (threshold_reaches hd)

theorem rounds_spec {δ : ℝ} (hd : 0 < δ) : 1/3 - δ/48 ≤ threshold (rounds hd) := by
  classical
  exact Nat.find_spec (threshold_reaches hd)

theorem rounds_le {δ : ℝ} (hd : 0 < δ) {t : ℕ} (ht : 1/3 - δ/48 ≤ threshold t) :
    rounds hd ≤ t := by
  classical
  exact Nat.find_min' (threshold_reaches hd) ht

/-- For the margin `1/83` twelve rounds suffice. -/
theorem twelve_rounds : rounds (δ := 1/83) (by norm_num) ≤ 12 := by
  apply rounds_le
  rw [threshold_closed 11]
  norm_num

/-- For the margin `1/83` the number of rounds is exactly twelve. -/
theorem rounds_eq_twelve : rounds (δ := 1/83) (by norm_num) = 12 := by
  refine le_antisymm twelve_rounds (not_lt.mp fun h => ?_)
  have hs := rounds_spec (δ := 1/83) (by norm_num)
  have hle : threshold (rounds (δ := 1/83) (by norm_num)) ≤ threshold 11 := by
    generalize rounds (δ := 1/83) (by norm_num) = r at h
    cases r with
    | zero => exact (threshold_zero.trans_le (by norm_num)).trans (quarter_le_threshold 10)
    | succ r => exact threshold_mono (by omega)
  rw [threshold_closed 10] at hle
  norm_num at hs hle
  linarith

variable {V C X : Type} [Fintype V] [Nonempty V]

/-- The sets `J_0 ⊇ J_1 ⊇ ⋯ ⊇ J_T` of survivors after `T` rounds. No arc of round `t`
joins two members of `J_t`, which is expressed by balance, and every candidate in
`J_{t-1}` reaches `J_t` by a path in `J_{t-1}` with at most two arcs. -/
structure Survivors (p : Profile V C) (T : ℕ) where
  J : Fin (T+1) → Finset C
  start : ∀ a, a ∈ J 0
  nonempty : ∀ t, (J t).Nonempty
  sub : ∀ t : Fin T, J t.succ ⊆ J t.castSucc
  survive : ∀ t : Fin T, (p.restrict (J t.succ)).balanced (threshold (t+1))
  reach : ∀ t : Fin T, ∀ a ∈ J t.castSucc, ∃ b ∈ J t.castSucc, ∃ c ∈ J t.succ,
    Step (p.arc (threshold (t+1))) a b ∧ Step (p.arc (threshold (t+1))) b c

namespace Survivors
variable {p : Profile V C} {T : ℕ}

instance (s : Survivors p T) (t : Fin (T+1)) : Nonempty (s.J t) := (s.nonempty t).to_subtype

/-- `J_t` is `q_t`-balanced. -/
theorem balanced (s : Survivors p T) (t : Fin (T+1)) :
    (p.restrict (s.J t)).balanced (threshold t) := by
  cases t using Fin.cases with
  | zero => simpa using (p.restrict (s.J 0)).balanced_zero
  | succ t => simpa using s.survive t

/-- One round on the candidates in `I`. -/
theorem one_round (p : Profile V C) (r : ℝ) (I : Finset C) (hI : I.Nonempty) :
    ∃ J : Finset C, J.Nonempty ∧ J ⊆ I ∧ (p.restrict J).balanced r ∧
      ∀ a ∈ I, ∃ b ∈ I, ∃ c ∈ J, Step (p.arc r) a b ∧ Step (p.arc r) b c := by
  have := hI.to_subtype
  obtain ⟨S,hS,hb,hr⟩ := (p.restrict I).choose_set r
  have lift {a b : I} (h : Step ((p.restrict I).arc r) a b) : Step (p.arc r) a.val b.val :=
    h.imp (congrArg _) fun h => ⟨fun e => h.1 (Subtype.ext e),h.2⟩
  refine ⟨S.map ⟨_,Subtype.val_injective⟩,hS.map,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp ha
    exact b.property
  · intro a b hn
    obtain ⟨a',ha,ha'⟩ := Finset.mem_map.mp a.property
    obtain ⟨b',hb',hb''⟩ := Finset.mem_map.mp b.property
    have h := hb ⟨a',ha⟩ ⟨b',hb'⟩ fun e => hn (Subtype.ext (by
      rw [← ha',← hb'']; exact congrArg (fun z => z.val.val) e))
    change r ≤ p.share a'.val b'.val at h
    change r ≤ p.share a.val b.val
    rw [← ha',← hb'']
    exact h
  · intro a ha
    obtain ⟨b,c,hc,h1,h2⟩ := hr ⟨a,ha⟩
    exact ⟨b.val,b.property,c.val,Finset.mem_map.mpr ⟨c,hc,rfl⟩,lift h1,lift h2⟩

variable [Fintype C] [Nonempty C]

/-- Every profile has a sequence of survivor sets of every length. -/
theorem exists_survivors (p : Profile V C) (T : ℕ) : Nonempty (Survivors p T) := by
  choose f h1 h2 h3 h4 using fun (r : ℝ) (I : {I : Finset C // I.Nonempty}) =>
    one_round p r I.val I.property
  let J (t : ℕ) : {I : Finset C // I.Nonempty} :=
    Nat.rec ⟨Finset.univ,Finset.univ_nonempty⟩
      (fun t I => ⟨f (threshold (t+1)) I,h1 _ I⟩) t
  exact ⟨⟨fun t => (J t).val,fun a => Finset.mem_univ a,fun t => (J t).property,
    fun t => h2 _ (J t),fun t => h3 _ (J t),fun t => h4 _ (J t)⟩⟩

end Survivors

variable {p : Profile V C} {T : ℕ}

/-- Follow the arcs from `a` through all rounds to candidates `a_t ∈ J_t`. -/
structure Trail (s : Survivors p T) (a : C) where
  c : ∀ t, s.J t
  start : (c 0).val = a
  step : ∀ t : Fin T, ∃ b ∈ s.J t.castSucc,
    Step (p.arc (threshold (t+1))) (c t.castSucc).val b ∧
      Step (p.arc (threshold (t+1))) b (c t.succ).val

theorem exists_trail (s : Survivors p T) (a : C) : Nonempty (Trail s a) := by
  choose b hb c hc h1 h2 using s.reach
  let f : ∀ t, s.J t := Fin.induction ⟨a,s.start a⟩
    (fun t x => ⟨c t x.val x.property,hc t x.val x.property⟩)
  refine ⟨⟨f,rfl,fun t => ⟨b t (f t.castSucc).val (f t.castSucc).property,hb _ _ _,h1 _ _ _,?_⟩⟩⟩
  rw [show f t.succ = _ from Fin.induction_succ _ _ t]
  exact h2 _ _ _

namespace Scene
variable [MetricSpace X] (x : Scene p X)

/-- Following one arc increases the cost by at most a factor of two. -/
theorem arc_cost {q : ℝ} (hq : q < 1/3) {a b : C} (h : Step (p.arc q) a b) :
    x.cost b ≤ 2 * x.cost a := by
  rcases h with rfl|h
  · linarith [x.nn a]
  · have hh := (x.path (by norm_num : (0:ℝ) < 2/3)
      (show 2/3 ≤ p.share b a by linarith [h.2])).2
    norm_num at hh
    exact hh

variable {s : Survivors p T} {a : C}

/-- The bound `SC(a_t) ≤ 4^t SC(a_0)`. -/
theorem trail_cost (u : Trail s a) (t : Fin (T+1)) :
    x.cost (u.c t).val ≤ 4^(t:ℕ) * x.cost a := by
  induction t using Fin.induction with
  | zero => simp [u.start]
  | succ t ih =>
    obtain ⟨b,_,h1,h2⟩ := u.step t
    have e1 := x.arc_cost (threshold_lt_third _) h1
    have e2 := x.arc_cost (threshold_lt_third _) h2
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ,pow_succ]
    linarith

/-- If `SC(a_0) = 0`, then every `a_t` costs zero. -/
theorem trail_zero (u : Trail s a) (h : x.cost a = 0) (t : Fin (T+1)) :
    x.cost (u.c t).val = 0 := by
  have := x.trail_cost u t
  rw [h,mul_zero] at this
  exact le_antisymm this (x.nn _)

/-- If `SC(a_0) = 0`, then every `a_t` is at the same point as `a_0`. -/
theorem trail_same (u : Trail s a) (h : x.cost a = 0) (t : Fin (T+1)) :
    x.z (u.c t).val = x.z a := by
  have at_voters {b : C} (hb : x.cost b = 0) (v : V) : dist (x.v v) (x.z b) = 0 := by
    have hl : x.cost b = ∑ i, (voters V).w i * dist (x.v i) (x.z b) := rfl
    rw [hl,Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg ((voters V).nn i) dist_nonneg)] at hb
    refine (mul_eq_zero.mp (hb v (Finset.mem_univ v))).resolve_left ?_
    change (Fintype.card V : ℝ)⁻¹ ≠ 0
    positivity
  have v := Classical.arbitrary V
  rw [← dist_eq_zero.mp (at_voters h v),← dist_eq_zero.mp (at_voters (x.trail_zero u h t) v)]

end Scene
end Voting
