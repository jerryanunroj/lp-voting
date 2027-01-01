import Voting.Exact
import Voting.Vanishing
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Appendix A.2. Distance ties and coincident locations affect neither the metric
optimum nor the optimum in `ℓ_s` for `1 < s < ∞`. Add vanishing coordinates that realize
the profile strictly, one for each voter and candidate, and combine the two distances by
the `ℓ_s` norm. For a general metric space the paper takes `s = 2`. For a realization in
`ℓ_s^d` the result is again in `ℓ_s`, with a larger dimension. -/
noncomputable section
open Filter Topology
open scoped Classical
namespace Voting

variable {V C X Y : Type} {p : Profile V C}

/-- Distinct locations and strict distance comparisons. -/
def Scene.strict [MetricSpace X] (x : Scene p X) : Prop :=
  Function.Injective (Sum.elim x.v x.z) ∧
    ∀ i b c, b ≠ c → p.pref i b c → dist (x.v i) (x.z b) < dist (x.v i) (x.z c)

/-- Points of another space at the same distances. -/
def Scene.transport [MetricSpace X] [MetricSpace Y] (x : Scene p X) (v : V → Y) (z : C → Y)
    (h : ∀ i b, dist (v i) (z b) = dist (x.v i) (x.z b)) : Scene p Y :=
  ⟨v,z,fun i b c hp => by rw [h,h]; exact x.comp i b c hp⟩

theorem Scene.transport_cost [Fintype V] [Nonempty V] [MetricSpace X] [MetricSpace Y]
    (x : Scene p X) (v : V → Y) (z : C → Y)
    (h : ∀ i b, dist (v i) (z b) = dist (x.v i) (x.z b)) : (x.transport v z h).cost = x.cost :=
  funext fun b => (voters V).congr fun i => h i b

/-- The image of a realization under an isometry. -/
def Scene.map [MetricSpace X] [MetricSpace Y] (x : Scene p X) (f : X → Y) (hf : Isometry f) :
    Scene p Y := x.transport (f ∘ x.v) (f ∘ x.z) fun _ _ => hf.dist_eq _ _

theorem Scene.map_cost [Fintype V] [Nonempty V] [MetricSpace X] [MetricSpace Y]
    (x : Scene p X) (f : X → Y) (hf : Isometry f) : (x.map f hf).cost = x.cost :=
  x.transport_cost _ _ _

theorem Scene.strict.map [MetricSpace X] [MetricSpace Y] {x : Scene p X} (hx : x.strict)
    (f : X → Y) (hf : Isometry f) : (x.map f hf).strict := by
  refine ⟨?_,fun i b c hn hp => ?_⟩
  · have e : Sum.elim (x.map f hf).v (x.map f hf).z = f ∘ Sum.elim x.v x.z := by
      funext i; cases i <;> rfl
    rw [e]
    exact hf.injective.comp hx.1
  · change dist (f _) (f _) < dist (f _) (f _)
    rw [hf.dist_eq,hf.dist_eq]
    exact hx.2 i b c hn hp

/-- The increments of `r ^ s` are strictly increasing for `1 < s`. -/
theorem increments {s r t : ℝ} (hs : 1 < s) (hr : 0 ≤ r) (ht : r < t) :
    (r+1)^s + t^s < r^s + (t+1)^s := by
  have hc := strictConvexOn_rpow hs
  have h1 : (0:ℝ) < t+1-r := by linarith
  let u := 1/(t+1-r)
  have hu : 0 < u := one_div_pos.mpr h1
  have hu' : u < 1 := (div_lt_one h1).mpr (by linarith)
  have he : u*(t+1-r) = 1 := one_div_mul_cancel h1.ne'
  have hm (w : ℝ) (h0 : 0 < w) (hw : w < 1) :
      ((1-w)*r+w*(t+1))^s < (1-w)*r^s+w*(t+1)^s :=
    hc.2 (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr (by linarith)) (by linarith)
      (sub_pos.mpr hw) h0 (by ring)
  have h2 := hm u hu hu'
  have h3 := hm (1-u) (sub_pos.mpr hu') (by linarith)
  rw [show (1-u)*r+u*(t+1) = r+1 by linarith] at h2
  rw [show (1-(1-u))*r+(1-u)*(t+1) = t by linarith] at h3
  linarith

namespace Perturb
variable {s : ℝ}
abbrev Spaces (s : ℝ) (V C : Type) [Fintype V] [Fintype C] :=
  PiLp (expo s) (fun _ : V ⊕ C => ℝ)

variable [Fintype V] [Fintype C]

/-- The point `e_v - ∑ rank_v(b) e_b`. -/
def left (s : ℝ) (p : Profile V C) (i : V) : Spaces s V C :=
  WithLp.toLp (expo s) (Sum.elim (fun j => bit (j=i)) (fun b => -(p.rank i b : ℝ)))
/-- The point `e_b`. -/
def right (s : ℝ) (V : Type) [Fintype V] (b : C) : Spaces s V C :=
  WithLp.toLp (expo s) (Sum.elim (fun _ => 0) (fun c => bit (c=b)))
def tag (s : ℝ) (p : Profile V C) := Sum.elim (left s p) (right s V)

theorem tag_injective (s : ℝ) (p : Profile V C) : Function.Injective (tag s p) := by
  rintro (i|b) (j|c) he
  · have h := congrArg (fun u : Spaces s V C => u (Sum.inl i)) he
    by_contra hn
    have hn' : i ≠ j := fun e => hn (by rw [e])
    simp [tag,left,hn',bit] at h
  · have h := congrArg (fun u : Spaces s V C => u (Sum.inl i)) he
    simp [tag,left,right,bit] at h
  · have h := congrArg (fun u : Spaces s V C => u (Sum.inl j)) he
    simp [tag,left,right,bit] at h
  · have h := congrArg (fun u : Spaces s V C => u (Sum.inr b)) he
    by_contra hn
    have hn' : b ≠ c := fun e => hn (by rw [e])
    simp [tag,right,hn',bit] at h

theorem pi_dist (hs : 1 ≤ s) {ι : Type} [Fintype ι] (x y : PiLp (expo s) (fun _ : ι => ℝ)) :
    dist x y ^ s = ∑ i, |x i - y i| ^ s := by
  have h0 : 0 < s := by linarith
  rw [PiLp.dist_eq_sum (by rw [expo_of hs]; exact h0),expo_of hs,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
    one_div_mul_cancel h0.ne',Real.rpow_one]
  rfl

/-- The formula for the auxiliary distances. -/
theorem power (hs : 1 ≤ s) (p : Profile V C) (i : V) (b : C) :
    dist (left s p i) (right s V b) ^ s = 1 + ∑ c, (p.rank i c : ℝ) ^ s +
      (((p.rank i b : ℝ) + 1) ^ s - (p.rank i b : ℝ) ^ s) := by
  have h0 : s ≠ 0 := by linarith
  have h1 : ∑ j : V, |bit (j=i) - 0| ^ s = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [bit]
    · intro j _ hj; simp [bit,hj,Real.zero_rpow h0]
    · simp
  have h2 : ∑ c, |-(p.rank i c : ℝ) - bit (c=b)| ^ s =
      ∑ c, ((p.rank i c : ℝ) ^ s +
        if c = b then ((p.rank i b : ℝ) + 1) ^ s - (p.rank i b : ℝ) ^ s else 0) := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : c = b
    · subst c
      rw [bit_of rfl,ite_eq_left rfl,
        abs_of_nonpos (by linarith [(p.rank i b).cast_nonneg (α := ℝ)])]
      ring_nf
    · rw [bit_not h,ite_eq_right h,sub_zero,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),add_zero]
  rw [pi_dist hs,Fintype.sum_sum_type]
  change ∑ j : V, |bit (j=i) - 0| ^ s + ∑ c, |-(p.rank i c : ℝ) - bit (c=b)| ^ s = _
  rw [h1,h2,Finset.sum_add_distrib,Finset.sum_ite_eq' Finset.univ b,
    ite_eq_left (Finset.mem_univ _)]
  ring

/-- The auxiliary distances strictly increase down each ballot. -/
theorem refines (hs : 1 < s) (p : Profile V C) (i : V) {b c : C} (h : b ≠ c)
    (hp : p.pref i b c) :
    dist (left s p i) (right s V b) ^ s < dist (left s p i) (right s V c) ^ s := by
  have hr : p.rank i b < p.rank i c := lt_of_le_of_ne hp fun e => h (p.inj i e)
  rw [power hs.le,power hs.le]
  linarith [increments hs (Nat.cast_nonneg (α := ℝ) (p.rank i b)) (Nat.cast_lt.mpr hr)]

abbrev Ext (s : ℝ) (X V C : Type) [Fintype V] [Fintype C] := WithLp (expo s) (X × Spaces s V C)

variable [MetricSpace X] (x : Scene p X)
def embed (s : ℝ) (n : ℕ) (i : V ⊕ C) : Ext s X V C :=
  WithLp.toLp (expo s) (Sum.elim x.v x.z i,eta n • tag s p i)

theorem embed_inj (s : ℝ) (n : ℕ) : Function.Injective (embed x s n) := by
  intro b c he
  have h : eta n • tag s p b = eta n • tag s p c := congrArg (fun a : Ext s X V C => a.snd) he
  exact tag_injective s p ((smul_right_inj (eta_pos n).ne').mp h)

theorem prod_dist (hs : 1 ≤ s) (a b : Ext s X V C) :
    dist a b ^ s = dist a.fst b.fst ^ s + dist a.snd b.snd ^ s := by
  have h0 : 0 < s := by linarith
  rw [WithLp.prod_dist_eq_add (by rw [expo_of hs]; exact h0),expo_of hs,
    ← Real.rpow_mul (by positivity),one_div_mul_cancel h0.ne',Real.rpow_one]

/-- The distance `d_δ` with `δ = eta n`. -/
theorem formula (hs : 1 ≤ s) (n : ℕ) (i : V) (b : C) :
    dist (embed x s n (.inl i)) (embed x s n (.inr b)) ^ s =
      dist (x.v i) (x.z b) ^ s + eta n ^ s * dist (left s p i) (right s V b) ^ s := by
  rw [prod_dist hs]
  change dist (x.v i) (x.z b) ^ s + dist (eta n • left s p i) (eta n • right s V b) ^ s = _
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (eta_pos n),
    Real.mul_rpow (eta_pos n).le dist_nonneg]

theorem order (hs : 1 < s) (n : ℕ) (i : V) (b c : C) (h : b ≠ c) (hp : p.pref i b c) :
    dist (embed x s n (.inl i)) (embed x s n (.inr b)) <
      dist (embed x s n (.inl i)) (embed x s n (.inr c)) := by
  have h0 : 0 < s := by linarith
  apply (Real.rpow_lt_rpow_iff dist_nonneg dist_nonneg h0).mp
  rw [formula x hs.le,formula x hs.le]
  exact add_lt_add_of_le_of_lt
    (Real.rpow_le_rpow dist_nonneg (x.comp _ _ _ hp) h0.le)
    (mul_lt_mul_of_pos_left (refines hs _ _ h hp) (Real.rpow_pos_of_pos (eta_pos _) _))

def perturbed (hs : 1 < s) (n : ℕ) : Scene p (Ext s X V C) where
  v i := embed x s n (.inl i)
  z b := embed x s n (.inr b)
  comp i b c hp := by
    by_cases h : b = c
    · rw [h]
    · exact (order x hs n i b c h hp).le

theorem strict (hs : 1 < s) (n : ℕ) : (perturbed x hs n).strict := by
  refine ⟨?_,order x hs n⟩
  rintro (i|b) (j|c) he <;> exact embed_inj x s n he

theorem tends_dist (hs : 1 < s) (i : V) (b : C) : Tendsto
    (fun n => dist ((perturbed x hs n).v i) ((perturbed x hs n).z b)) atTop
      (𝓝 (dist (x.v i) (x.z b))) := by
  have h0 : 0 < s := by linarith
  have he : Tendsto (fun n => eta n ^ s) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 s (.inr h0.le)).tendsto).comp eta_zero
    rwa [Real.zero_rpow h0.ne'] at h
  have ht := (Real.continuousAt_rpow_const _ (1/s) (.inr (one_div_pos.mpr h0).le)).tendsto.comp
    ((he.mul_const (dist (left s p i) (right s V b) ^ s)).const_add (dist (x.v i) (x.z b) ^ s))
  have root (a : ℝ) (ha : 0 ≤ a) : (a^s)^(1/s) = a := by
    rw [← Real.rpow_mul ha,mul_one_div_cancel h0.ne',Real.rpow_one]
  rw [zero_mul,add_zero,root _ dist_nonneg] at ht
  refine ht.congr fun n => ?_
  change (_ + _) ^ (1/s) = _
  rw [← formula x hs.le n i b,root _ dist_nonneg]
  rfl

/-- The space `ℓ_s^d` with the auxiliary coordinates is `ℓ_s^{d+|V|+|C|}`. -/
theorem flatten (hs : 1 ≤ s) (d : ℕ) : ∃ f : Ext s (Space s d) V C →
    Space s (d + Fintype.card V + Fintype.card C), Isometry f := by
  let e : Fin (d + Fintype.card V + Fintype.card C) ≃ Fin d ⊕ (V ⊕ C) :=
    (Fintype.equivFinOfCardEq (by simp [add_assoc])).symm
  refine ⟨fun a => WithLp.toLp (expo s) fun j => Sum.elim a.fst.ofLp a.snd.ofLp (e j),
    Isometry.of_dist_eq fun a b => ?_⟩
  have h0 : 0 < s := by linarith
  apply (Real.rpow_left_inj dist_nonneg dist_nonneg h0.ne').mp
  rw [prod_dist hs,pi_dist hs,pi_dist hs,pi_dist hs]
  change ∑ j, |Sum.elim a.fst.ofLp a.snd.ofLp (e j) - Sum.elim b.fst.ofLp b.snd.ofLp (e j)| ^ s = _
  rw [Equiv.sum_comp e fun j =>
    |Sum.elim a.fst.ofLp a.snd.ofLp j - Sum.elim b.fst.ofLp b.snd.ofLp j| ^ s,
    Fintype.sum_sum_type]
  rfl

end Perturb

variable [Fintype V] [Fintype C]

/-- Every realization in a metric space is a limit of strict realizations with distinct
locations. -/
theorem Scene.strict_limit [MetricSpace X] (x : Scene p X) :
    ∃ (Y : Type) (_ : MetricSpace Y) (y : ℕ → Scene p Y), (∀ n, (y n).strict) ∧
      ∀ i b, Tendsto (fun n => dist ((y n).v i) ((y n).z b)) atTop (𝓝 (dist (x.v i) (x.z b))) :=
  ⟨_,inferInstance,Perturb.perturbed x one_lt_two,Perturb.strict x one_lt_two,
    Perturb.tends_dist x one_lt_two⟩

/-- Every realization in `ℓ_s^d` with `1 < s` is a limit of strict realizations with
distinct locations in `ℓ_s^{d+n+m}`. -/
theorem Scene.strict_limit_lp {s : ℝ} (hs : 1 < s) {d : ℕ} (x : Scene p (Space s d)) :
    ∃ y : ℕ → Scene p (Space s (d + Fintype.card V + Fintype.card C)), (∀ n, (y n).strict) ∧
      ∀ i b, Tendsto (fun n => dist ((y n).v i) ((y n).z b)) atTop
        (𝓝 (dist (x.v i) (x.z b))) := by
  obtain ⟨f,hf⟩ := Perturb.flatten (V := V) (C := C) hs.le d
  refine ⟨fun n => (Perturb.perturbed x hs n).map f hf,
    fun n => (Perturb.strict x hs n).map f hf,fun i b => ?_⟩
  exact (Perturb.tends_dist x hs i b).congr fun n => (hf.dist_eq _ _).symm

variable [Nonempty V]

omit [Fintype C] in
/-- If the distances between voters and candidates converge, so do the costs. -/
theorem cost_limit {Z : ℕ → Type} [∀ n, MetricSpace (Z n)] [MetricSpace X] {x : Scene p X}
    {y : ∀ n, Scene p (Z n)} (h : ∀ i b,
      Tendsto (fun n => dist ((y n).v i) ((y n).z b)) atTop (𝓝 (dist (x.v i) (x.z b)))) (b : C) :
    Tendsto (fun n => (y n).cost b) atTop (𝓝 (x.cost b)) :=
  tendsto_finsetSum Finset.univ fun i _ => (h i b).const_mul ((voters V).w i)

/-- A guarantee on a sequence of realizations holds for the limit. -/
theorem guarantee_limit {Z : ℕ → Type} [∀ n, MetricSpace (Z n)] [MetricSpace X] {x : Scene p X}
    {y : ∀ n, Scene p (Z n)} (h : ∀ i b,
      Tendsto (fun n => dist ((y n).v i) ((y n).z b)) atTop (𝓝 (dist (x.v i) (x.z b))))
    {P : Lot C} {D : ℝ} {a : C} (hg : ∀ n, P.E (y n).cost ≤ D * (y n).cost a) :
    P.E x.cost ≤ D * x.cost a :=
  le_of_tendsto_of_tendsto'
    (tendsto_finsetSum Finset.univ fun b _ => (cost_limit h b).const_mul (P.w b))
    ((cost_limit h a).const_mul D) hg

/-- A guarantee in all metric spaces, for strict realizations with distinct locations only. -/
def StrictGeneral (D : ℝ) (p : Profile V C) (P : Lot C) :=
  ∀ (X : Type) [MetricSpace X] (x : Scene p X), x.strict → ∀ a, P.E x.cost ≤ D * x.cost a

/-- A guarantee in `ℓ_s`, for strict realizations with distinct locations only. -/
def StrictInLp (s D : ℝ) (p : Profile V C) (P : Lot C) :=
  ∀ (d : ℕ) (x : Scene p (Space s d)), x.strict → ∀ a, P.E x.cost ≤ D * x.cost a

/-- Appendix A.2 for general metric spaces. -/
theorem general_iff_strict (D : ℝ) (P : Lot C) : General D p P ↔ StrictGeneral D p P := by
  refine ⟨fun h X _ x _ a => h X x a,fun h X _ x a => ?_⟩
  obtain ⟨Y,_,y,hy,ht⟩ := x.strict_limit
  exact guarantee_limit ht fun n => h Y (y n) (hy n) a

/-- Appendix A.2 for `ℓ_s` with `1 < s < ∞`. -/
theorem inLp_iff_strict {s : ℝ} (hs : 1 < s) (D : ℝ) (P : Lot C) :
    InLp s D p P ↔ StrictInLp s D p P := by
  refine ⟨fun h d x _ a => h d x a,fun h d x a => ?_⟩
  obtain ⟨y,hy,ht⟩ := x.strict_limit_lp hs
  exact guarantee_limit ht fun n => h _ (y n) (hy n) a

theorem across_iff_strict {I : Set ℝ} (hI : ∀ s ∈ I, 1 < s) (D : ℝ) (P : Lot C) :
    Across I D p P ↔ ∀ s ∈ I, StrictInLp s D p P :=
  forall₂_congr fun s hs => inLp_iff_strict (hI s hs) D P

/-- The metric optimum for strict realizations with distinct locations. -/
def DMetStrict := sInf {d : ℝ |
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), ∃ P : Lot C, StrictGeneral d p P}
/-- The optimum in `ℓ_s` for strict realizations with distinct locations. -/
def DLpStrict (s : ℝ) := sInf {d : ℝ |
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), ∃ P : Lot C, StrictInLp s d p P}

theorem strict_metric_eq : DMetStrict = DMet := by
  simp only [DMetStrict,DMet,MetricBound,general_iff_strict]
theorem strict_lp_eq {s : ℝ} (hs : 1 < s) : DLpStrict s = DLp s := by
  simp only [DLpStrict,DLp,LpBound,inLp_iff_strict hs]

end Voting
