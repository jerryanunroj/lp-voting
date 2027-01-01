import Voting.Vanishing
import Voting.Lot
import Mathlib.Topology.Sequences

/-! The four-coordinate compactness argument of Section 3.4.
The coordinates are recorded before subtraction of one. -/
noncomputable section
open Filter Topology
namespace Voting

structure Fraction where
  r : ℝ
  pos : 0 < r
  lt : r < 1

def Fraction.blend (s : Fraction) (a b : ℝ) := (1-s.r)*a + s.r*b

structure Weights where
  first : Fraction
  second : Fraction
  third : Fraction

namespace Weights
variable (w : Weights)
def w₀ := 1-w.first.r
def w₁ := w.first.r*(1-w.second.r)
def w₂ := w.first.r*w.second.r*(1-w.third.r)
def w₃ := w.first.r*w.second.r*w.third.r
theorem positive : 0 < w.w₀ ∧ 0 < w.w₁ ∧ 0 < w.w₂ ∧ 0 < w.w₃ :=
  ⟨sub_pos.mpr w.first.lt,mul_pos w.first.pos (sub_pos.mpr w.second.lt),
    mul_pos (mul_pos w.first.pos w.second.pos) (sub_pos.mpr w.third.lt),
    mul_pos (mul_pos w.first.pos w.second.pos) w.third.pos⟩
theorem total : w.w₀ + w.w₁ + w.w₂ + w.w₃ = 1 := by
  unfold w₀ w₁ w₂ w₃
  ring

def linear (a b c d : ℝ) := w.first.blend a (w.second.blend b (w.third.blend c d))
theorem expand (a b c d : ℝ) :
    w.linear a b c d = w.w₀*a + w.w₁*b + w.w₂*c + w.w₃*d := by
  unfold linear Fraction.blend w₀ w₁ w₂ w₃
  ring

variable {C : Type} [Fintype C]
def lottery (a b c d : Lot C) : Lot C :=
  a.mix (b.mix (c.mix d w.third.r w.third.pos.le w.third.lt.le)
    w.second.r w.second.pos.le w.second.lt.le)
    w.first.r w.first.pos.le w.first.lt.le
theorem lottery_E (a b c d : Lot C) (f : C → ℝ) :
    (w.lottery a b c d).E f = w.linear (a.E f) (b.E f) (c.E f) (d.E f) := by
  simp only [lottery,Lot.mix_E,linear,Fraction.blend]
theorem lottery_w (a b c d : Lot C) (i : C) :
    (w.lottery a b c d).w i = w.w₀*a.w i + w.w₁*b.w i + w.w₂*c.w i + w.w₃*d.w i :=
  w.expand _ _ _ _
end Weights

namespace Slices
open Set

abbrev Four := ℝ × ℝ × ℝ × ℝ
def Lex (x : Four) :=
  x.1 ≤ 1 ∧ (x.1 = 1 → x.2.1 ≤ 1 ∧
    (x.2.1 = 1 → x.2.2.1 ≤ 1 ∧ (x.2.2.1 = 1 → x.2.2.2 < 1)))
def combine (w : Weights) (x : Four) := w.linear x.1 x.2.1 x.2.2.1 x.2.2.2

theorem continuous_combine (w : Weights) : Continuous (combine w) := by
  unfold combine Weights.linear Fraction.blend
  fun_prop

/-- The induction step on compact slices. A failure for arbitrarily
small positive mixing probabilities would give a limit point at which
the first cost is one and the second is at least one. -/
theorem join {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ K, f x ≤ 1) (hu : ∀ x ∈ K, f x = 1 → g x < 1) :
    ∃ t : Fraction, ∀ x ∈ K, t.blend (f x) (g x) < 1 := by
  by_contra! hn
  let t (n : ℕ) : Fraction := ⟨eta (n+1),eta_pos _,
    by unfold eta; rw [div_lt_iff₀ (by positivity),one_mul]; norm_num; positivity⟩
  choose x hx hh using fun n => hn (t n)
  have ht : Tendsto (fun n => (t n).r) atTop (𝓝 0) :=
    eta_zero.comp (tendsto_add_atTop_nat 1)
  obtain ⟨a,ha,φ,hφ,he⟩ := hK.tendsto_subseq hx
  have hv := ht.comp hφ.tendsto_atTop
  have h1 := (hf.tendsto a).comp he
  have h2 := (hg.tendsto a).comp he
  have h3 := ((hv.const_sub 1).mul h1).add (hv.mul h2)
  have heq : f a = 1 := by
    refine le_antisymm (h a ha) ?_
    have hl : 1 ≤ (1-0)*f a + 0*g a :=
      ge_of_tendsto h3 (.of_forall fun n => hh (φ n))
    simpa using hl
  apply (hu a ha heq).not_ge
  apply ge_of_tendsto h2
  refine .of_forall fun n => ?_
  let j := φ n
  have hw : 1 ≤ (1-(t j).r)*f (x j) + (t j).r*g (x j) := hh j
  change 1 ≤ g (x j)
  apply (mul_le_mul_iff_right₀ (t j).pos).mp
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr (t j).lt.le) (h _ (hx j))]

theorem choose_weights {K : Set Four} (hK : IsCompact K) (hl : ∀ x ∈ K, Lex x) :
    ∃ w : Weights, ∀ x ∈ K, combine w x < 1 := by
  let K₁ := K ∩ {x | x.1 = 1}
  let K₂ := K₁ ∩ {x | x.2.1 = 1}
  have h1 : IsCompact K₁ := hK.inter_right (isClosed_eq continuous_fst continuous_const)
  have h2 : IsCompact K₂ := h1.inter_right (isClosed_eq continuous_snd.fst continuous_const)
  obtain ⟨r,hr⟩ := join h2 continuous_snd.snd.fst continuous_snd.snd.snd
    (fun x hx => (((hl x hx.1.1).2 hx.1.2).2 hx.2).1)
    (fun x hx => (((hl x hx.1.1).2 hx.1.2).2 hx.2).2)
  obtain ⟨s,hs⟩ := join h1 continuous_snd.fst
    (g := fun x => r.blend x.2.2.1 x.2.2.2) (by unfold Fraction.blend; fun_prop)
    (fun x hx => ((hl x hx.1).2 hx.2).1) (fun x hx h => hr x ⟨hx,h⟩)
  obtain ⟨v,hv⟩ := join hK continuous_fst
    (g := fun x => s.blend x.2.1 (r.blend x.2.2.1 x.2.2.2))
    (by unfold Fraction.blend; fun_prop)
    (fun x hx => (hl x hx).1) (fun x hx h => hs x ⟨hx,h⟩)
  exact ⟨⟨v,s,r⟩,hv⟩

variable {α : Type*}
def Bounded (B : ℝ) (x : α → ℝ) := ∀ a, 0 ≤ x a ∧ x a ≤ B
def limits (e : α → ℝ) (X : α → Four) :=
  {x : Four | ((0:ℝ),x) ∈ closure (range fun a => (e a,X a))}

theorem limit_iff {e : α → ℝ} {X : α → Four} {x : Four} :
    x ∈ limits e X ↔
    ∃ f : ℕ → α, Tendsto (e ∘ f) atTop (𝓝 0) ∧ Tendsto (X ∘ f) atTop (𝓝 x) := by
  unfold limits
  rw [mem_ofPred_eq,mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨z,hz,ht⟩
    choose f hf using hz
    have he : z = fun n => (e (f n),X (f n)) := funext (fun n => (hf n).symm)
    rw [he] at ht
    exact ⟨f,ht.fst_nhds,ht.snd_nhds⟩
  · rintro ⟨f,hf,hx⟩
    exact ⟨_,fun n => ⟨f n,rfl⟩,hf.prodMk_nhds hx⟩

theorem compact_limits (e : α → ℝ) {X : α → Four} {u : Four}
    (hb : ∀ a, X a ∈ Icc 0 u) : IsCompact (limits e X) := by
  have hc : IsClosed (limits e X) :=
    isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  refine (isCompact_Icc (a := 0) (b := u)).of_isClosed_subset hc ?_
  intro x hx
  obtain ⟨f,_,ht⟩ := limit_iff.mp hx
  exact isClosed_Icc.mem_of_tendsto ht (.of_forall fun n => hb (f n))

/-- Uniform strict improvement for small excess in the metric benchmark.
Recording the excess together with the costs realizes the limiting set
as the zero-excess section of a single closed set. -/
theorem four {e : α → ℝ} {X : α → Four} {u : Four}
    (he : ∀ a, 0 ≤ e a) (hb : ∀ a, X a ∈ Icc 0 u)
    (hl : ∀ (f : ℕ → α) (x : Four), Tendsto (e ∘ f) atTop (𝓝 0) →
      Tendsto (X ∘ f) atTop (𝓝 x) → Lex x) :
    ∃ w : Weights, ∃ b : ℝ, 0 < b ∧ ∀ a, e a < b → combine w (X a) ≤ 1-b := by
  have hm (x) (hx : x ∈ limits e X) : Lex x := by
    obtain ⟨f,he',ht⟩ := limit_iff.mp hx
    exact hl f x he' ht
  obtain ⟨w,hw⟩ := choose_weights (compact_limits e hb) hm
  refine ⟨w,?_⟩
  by_contra! hn
  choose f hf hu using fun n => hn (eta n) (eta_pos n)
  have ht : Tendsto (e ∘ f) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds eta_zero
      (fun n => he (f n)) (fun n => (hf n).le)
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq (x := X ∘ f) (fun n => hb (f n))
  apply (hw x (limit_iff.mpr ⟨f ∘ φ,ht.comp hφ.tendsto_atTop,hx⟩)).not_ge
  have hs := le_of_tendsto_of_tendsto ((eta_zero.comp hφ.tendsto_atTop).const_sub 1)
    (((continuous_combine w).tendsto _).comp hx) (.of_forall fun n => (hu (φ n)).le)
  rwa [sub_zero] at hs

end Slices
end Voting
