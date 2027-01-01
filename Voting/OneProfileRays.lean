import Voting.Weighted
import Voting.Support
import Mathlib.Analysis.Convex.StrictConvexBetween

/-! Sections 4.2 and 4.3. A metric lottery that is tight against a comparator ranked
last by some voter. In a strictly convex space the labels lie on two opposite rays, and
all voters are at the comparator or halfway between it and one other location. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting

theorem Lot.zero_of_E {A : Type} [Fintype A] (P : Lot A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a)
    (he : P.E f = 0) {a : A} (ha : 0 < P.w a) : f a = 0 :=
  (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (P.nn a) (h a)).mp he a
    (mem_univ a))).resolve_left ha.ne'

theorem Lot.exists_pos {A : Type} [Fintype A] (P : Lot A) : ∃ a, 0 < P.w a := by
  by_contra! h
  linarith [P.total,sum_nonpos fun a (_ : a ∈ univ) => h a]

theorem Lot.congr_pos {A : Type} [Fintype A] (P : Lot A) {f g : A → ℝ}
    (h : ∀ a, 0 < P.w a → f a = g a) : P.E f = P.E g := by
  refine sum_congr rfl fun a _ => ?_
  rcases (P.nn a).eq_or_lt with h0|ha
  · rw [← h0,zero_mul,zero_mul]
  · rw [h a ha]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]

/-- Equation (mid) with Lemma 5(a): a point that supports `c`, on the ray through `v`,
supports no point on the opposite ray. -/
theorem no_opposite {a v c y u : X} (hv : v ≠ a) (hc : dist a c = dist v a + dist v c)
    (hc' : dist v a < dist a c) (hy : y ≠ a) (he : dist v y = dist v a + dist a y)
    (hu : dist u c ≤ dist u a) (hu' : dist u y ≤ dist u a) : False := by
  have hj : v - a ≠ 0 := sub_ne_zero.mpr hv
  have h₁ : SameRay ℝ (v - a) (c - v) := by
    rw [sameRay_iff_norm_add,show v - a + (c - v) = c - a by abel]
    rw [dist_comm a c,dist_comm v c] at hc
    simpa only [dist_eq_norm] using hc
  have h₂ : SameRay ℝ (v - a) (a - y) := by
    rw [sameRay_iff_norm_add,show v - a + (a - y) = v - y by abel]
    simpa only [dist_eq_norm] using he
  have hcv : c - v ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,dist_comm] at hc'
    exact hc'.false
  obtain ⟨r,s,hr,hs,h⟩ := h₁.exists_pos hj hcv
  obtain ⟨r',s',hr',hs',h'⟩ := h₂.exists_pos hj (sub_ne_zero.mpr hy.symm)
  have ec : c - a = (1 + r/s) • (v - a) := by
    have : c - v = (r/s) • (v - a) := by
      rw [div_eq_inv_mul,mul_smul,h,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
    rw [add_smul,one_smul,← this]
    abel
  have ey : y - a = -((r'/s') • (v - a)) := by
    rw [div_eq_inv_mul,mul_smul,h',smul_smul,inv_mul_cancel₀ hs'.ne',one_smul]
    abel
  refine Supports.not_opposite (x := u - a) hj (t := 1 + r/s) (r := r'/s')
    (by positivity) (by positivity) ⟨?_,?_⟩
  · rw [Supports,← ec,sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm]
    exact hu
  · rw [Supports,← ey,sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm]
    exact hu'

variable {V C : Type} [Fintype V] [Fintype C]

/-- The certificate of a tight lottery, read at a comparator `a` that a voter ranks last. -/
structure Tied (W : Lot V) (p : Profile V C) (P : Lot C) (x : Scene p X) (a : C) (L : ℝ) where
  Q : Lot (Choice p)
  flow : Choice.GoodBy W P Q L a
  loss : ∀ w : Sample p, 0 < (Choice.draws W P Q).w w →
    dist (x.v (Sample.v w)) (x.z (Sample.b w)) =
      dist (x.v (Sample.v w)) (x.z a) + dist (x.z a) (x.z (Sample.s w))
  same : ∀ w : Sample p, 0 < (Choice.draws W P Q).w w → x.v (Sample.v w) = x.z a →
    dist (x.z a) (x.z (Sample.c w)) = dist (x.z a) (x.z (Sample.f w))
  labels : ∀ w : Sample p, 0 < (Choice.draws W P Q).w w → x.v (Sample.v w) ≠ x.z a →
    Sample.s w = a ∧ Sample.f w = a ∧
      dist (x.z a) (x.z (Sample.c w)) = 2 * dist (x.v (Sample.v w)) (x.z a)

variable {W : Lot V} {p : Profile V C} {P : Lot C} {x : Scene p X} {a : C} {L : ℝ}

/-- Equality in the certificate, together with a voter who supports every candidate. -/
theorem exists_tied (hL : 0 < L) (hg : AgainstBy W (1+2*L) p P a)
    (he : P.E (x.costBy W) = (1+2*L) * x.costBy W a) {u : V} (hu : ∀ c, p.pref u c a)
    (hi : ∀ j, x.z j = x.z a → j = a) : Nonempty (Tied W p P x a L) := by
  obtain ⟨Q,hQ⟩ := (metric_certificateBy hL).mp hg
  let t : Trial p X := ⟨W,x,a,P,Q,L,hL,hQ,1,one_pos⟩
  have hs := t.slack
  rw [show t.slackCost = 0 by change 1 * ((1+2*L)*x.costBy W a - P.E (x.costBy W)) = 0
                              rw [he]; ring] at hs
  have g0 : 0 ≤ t.law.E t.g := t.law.ge t.gn
  have h0 : 0 ≤ t.law.E t.h := t.law.ge t.hn
  have hg0 : t.law.E t.g = 0 := by linarith [mul_nonneg hL.le h0]
  have hh0 : t.law.E t.h = 0 := by
    have : L * t.law.E t.h = 0 := by linarith [show t.L = L from rfl]
    exact (mul_eq_zero.mp this).resolve_left hL.ne'
  have loss (w : Sample p) (hw : 0 < (Choice.draws W P Q).w w) :
      dist (x.v (Sample.v w)) (x.z (Sample.b w)) =
        dist (x.v (Sample.v w)) (x.z a) + dist (x.z a) (x.z (Sample.s w)) := by
    have h := t.law.zero_of_E t.gn hg0 hw
    change 1 * dist (x.z a) _ - 1 * (dist _ _ - dist _ (x.z a)) = 0 at h
    linarith
  have hh (w : Sample p) (hw : 0 < (Choice.draws W P Q).w w) :
      2 * dist (x.v (Sample.v w)) (x.z a) - dist (x.z a) (x.z (Sample.c w)) +
        dist (x.z a) (x.z (Sample.f w)) = 0 := by
    have h := t.law.zero_of_E t.hn hh0 hw
    change 2 * 1 * dist _ (x.z a) - 1 * dist (x.z a) _ + 1 * dist (x.z a) _ = 0 at h
    linarith
  refine ⟨⟨Q,hQ,loss,?_,?_⟩⟩
  · intro w hw hv
    have := hh w hw
    rw [hv,dist_self] at this
    linarith
  · intro w hw hv
    have h₁ := loss w hw
    have h₂ := hh w hw
    have hbs := x.comp _ _ _ (Sample.bs w)
    have hcf := x.comp _ _ _ (Sample.cf w)
    have tc := dist_triangle (x.z a) (x.v (Sample.v w)) (x.z (Sample.c w))
    have ts := dist_triangle (x.v (Sample.v w)) (x.z a) (x.z (Sample.s w))
    have tf := dist_triangle (x.v (Sample.v w)) (x.z a) (x.z (Sample.f w))
    rw [dist_comm (x.z a) (x.v (Sample.v w))] at tc
    have hpos := dist_pos.mpr hv
    have hf0 := dist_nonneg (x := x.z a) (y := x.z (Sample.f w))
    have key (y : C) (hy : dist (x.v (Sample.v w)) (x.z y) =
        dist (x.v (Sample.v w)) (x.z a) + dist (x.z a) (x.z y)) : y = a := by
      by_contra hn
      exact no_opposite hv (by linarith) (by linarith) (fun h => hn (hi y h)) hy
        (x.comp u _ _ (hu (Sample.c w))) (x.comp u _ _ (hu y))
    have ef := key _ (by linarith)
    refine ⟨key _ (by linarith),ef,?_⟩
    rw [ef,dist_self] at h₂
    linarith

namespace Tied
variable (T : Tied W p P x a L)
include T

omit [NormedSpace ℝ X] [StrictConvexSpace ℝ X] in
/-- Equation (radial), in integrated form. -/
theorem radial (φ : ℝ → ℝ) (h0 : φ 0 = 0) :
    L * W.E (fun v => φ (2 * dist (x.v v) (x.z a))) =
      W.law (fun v => x.v v = x.z a) * P.E (fun b => φ (dist (x.z a) (x.z b))) := by
  let g (j : C) := φ (dist (x.z a) (x.z j))
  have h := T.flow.integrate g
  have ga : g a = 0 := by simp [g,h0]
  rw [ga,neg_zero] at h
  have e : (Choice.draws W P T.Q).E (Sample.G L g) = (Choice.draws W P T.Q).E fun w =>
      L * φ (2 * dist (x.v (Sample.v w)) (x.z a)) -
        bit (x.v (Sample.v w) = x.z a) * φ (dist (x.z a) (x.z (Sample.b w))) := by
    refine Lot.congr_pos _ fun w hw => ?_
    unfold Sample.G
    by_cases hv : x.v (Sample.v w) = x.z a
    · have h₁ := T.loss w hw
      rw [hv,dist_self,zero_add] at h₁
      simp only [g,T.same w hw hv,hv,dist_self,mul_zero,h0,bit_of,one_mul,h₁]
      ring
    · obtain ⟨hs,hf,hc⟩ := T.labels w hw hv
      rw [hs,hf,ga,bit_not hv]
      simp only [g,hc]
      ring
  rw [e,Choice.draw_E] at h
  simp only [Sample.v,Sample.b,Lot.const,Lot.sub,Lot.mul,Lot.mul'] at h
  rw [Lot.prob]
  linarith

omit [NormedSpace ℝ X] [StrictConvexSpace ℝ X] in
theorem sample (hW : ∀ v, 0 < W.w v) {b : C} (hb : 0 < P.w b) {v : V}
    (hv : x.v v ≠ x.z a) :
    p.pref v b a ∧ dist (x.v v) (x.z b) = dist (x.v v) (x.z a) := by
  obtain ⟨k,hk⟩ := T.Q.exists_pos
  let w : Sample p := (v,b,k)
  have hw : 0 < (Choice.draws W P T.Q).w w := mul_pos (hW v) (mul_pos hb hk)
  have hs := (T.labels w hw hv).1
  have h := T.loss w hw
  rw [hs,dist_self,add_zero] at h
  exact ⟨hs ▸ Sample.bs w,h⟩

end Tied

/-- The step of Proposition 3 for a comparator ranked last by some voter. The conclusion
speaks only about the ballots and the lottery. -/
theorem last_step (hW : ∀ v, 0 < W.w v) (hL : 0 < L) (hg : AgainstBy W (1+2*L) p P a)
    (hc : 0 < x.costBy W a) (he : P.E (x.costBy W) = (1+2*L) * x.costBy W a)
    {u : V} (hu : ∀ c, p.pref u c a) (hi : ∀ j, x.z j = x.z a → j = a)
    (hii : ∃ j, (1+2*L) * x.costBy W a < x.costBy W j) :
    0 < P.w a ∧ (∃ v, p.fav v a) ∧ ∀ v, p.fav v a ∨ ∀ b, 0 < P.w b → p.pref v b a := by
  obtain ⟨T⟩ := exists_tied hL hg he hu hi
  obtain ⟨j,hj⟩ := hii
  have hja : j ≠ a := by
    rintro rfl
    linarith [mul_pos hL hc]
  have hu0 : x.v u ≠ x.z a := by
    intro h
    have := x.comp u _ _ (hu j)
    rw [h,dist_self] at this
    exact hja (hi j (dist_le_zero.mp this).symm)
  -- the smallest distance of a voter away from the comparator
  obtain ⟨v₁,hv₁,hmin⟩ := exists_min_image (univ.filter fun v => x.v v ≠ x.z a)
    (fun v => dist (x.v v) (x.z a)) ⟨u,by simpa using hu0⟩
  replace hv₁ : x.v v₁ ≠ x.z a := (mem_filter.mp hv₁).2
  replace hmin (v) (hv : x.v v ≠ x.z a) : dist (x.v v₁) (x.z a) ≤ dist (x.v v) (x.z a) :=
    hmin v (by simpa using hv)
  let r := dist (x.v v₁) (x.z a)
  have hr : 0 < r := dist_pos.mpr hv₁
  let z := W.law fun v => x.v v = x.z a
  have hz : 0 ≤ z := W.law.nonneg _
  have h₁ : L * (2 * x.costBy W a) = z * P.E fun b => dist (x.z a) (x.z b) := by
    have := T.radial id rfl
    simp only [id,Lot.mul] at this
    exact this
  have hz' : 0 < z := by
    refine hz.lt_of_ne fun h => ?_
    rw [← h,zero_mul] at h₁
    linarith [mul_pos hL hc]
  have hB (b) (hb : 0 < P.w b) : dist (x.z a) (x.z b) ≤ 2*r := by
    have := (T.sample hW hb hv₁).2
    linarith [dist_triangle_left (x.z a) (x.z b) (x.v v₁),show dist (x.v v₁) (x.z a) = r from rfl]
  have h₂ := T.radial (fun t => t*(t-2*r)) (zero_mul _)
  have hl (v) : 0 ≤ 2*dist (x.v v) (x.z a) * (2*dist (x.v v) (x.z a)-2*r) := by
    by_cases hv : x.v v = x.z a
    · simp [hv]
    · exact mul_nonneg (by positivity) (by linarith [hmin v hv])
  have hq (b) (hb : 0 < P.w b) : 0 ≤ dist (x.z a) (x.z b) * (2*r-dist (x.z a) (x.z b)) :=
    mul_nonneg dist_nonneg (sub_nonneg.mpr (hB b hb))
  have hq' : 0 ≤ P.E fun b => dist (x.z a) (x.z b) * (2*r-dist (x.z a) (x.z b)) := by
    refine sum_nonneg fun b _ => ?_
    rcases (P.nn b).eq_or_lt with h0|hb
    · rw [← h0,zero_mul]
    · exact mul_nonneg hb.le (hq b hb)
  have hneg : P.E (fun b => dist (x.z a) (x.z b) * (dist (x.z a) (x.z b)-2*r)) =
      -P.E fun b => dist (x.z a) (x.z b) * (2*r-dist (x.z a) (x.z b)) := by
    rw [← neg_one_mul,← Lot.mul]
    exact Lot.congr _ fun b => by ring
  rw [hneg] at h₂
  have hl' := W.ge hl
  have e₁ : W.E (fun v => 2*dist (x.v v) (x.z a) * (2*dist (x.v v) (x.z a)-2*r)) = 0 := by
    refine le_antisymm ?_ hl'
    by_contra! hn
    linarith [mul_pos hL hn,mul_nonneg hz hq']
  have e₂ : P.E (fun b => dist (x.z a) (x.z b) * (2*r-dist (x.z a) (x.z b))) = 0 := by
    rw [e₁,mul_zero] at h₂
    have : z * P.E (fun b => dist (x.z a) (x.z b) * (2*r-dist (x.z a) (x.z b))) = 0 := by
      linarith
    exact (mul_eq_zero.mp this).resolve_left hz'.ne'
  have hR (v) (hv : x.v v ≠ x.z a) : dist (x.v v) (x.z a) = r := by
    have := W.zero_of_E hl e₁ (hW v)
    have h' := (mul_eq_zero.mp this).resolve_left (by have := dist_pos.mpr hv; positivity)
    linarith
  have hrad (b) (hb : 0 < P.w b) (hba : b ≠ a) : dist (x.z a) (x.z b) = 2*r := by
    have hs : P.w b * (dist (x.z a) (x.z b) * (2*r-dist (x.z a) (x.z b))) = 0 := by
      refine (sum_eq_zero_iff_of_nonneg fun c _ => ?_).mp e₂ b (mem_univ b)
      rcases (P.nn c).eq_or_lt with h0|hc
      · rw [← h0,zero_mul]
      · exact mul_nonneg hc.le (hq c hc)
    have h' := (mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hb.ne')).resolve_left
      (dist_pos.mpr fun h => hba (hi b h.symm)).ne'
    linarith
  have hEpos : 0 < P.E fun b => dist (x.z a) (x.z b) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hz hn,mul_pos hL hc]
  obtain ⟨b,hb,hba⟩ : ∃ b, 0 < P.w b ∧ b ≠ a := by
    by_contra! hn
    have : P.E (fun b => dist (x.z a) (x.z b)) = P.E fun _ => 0 :=
      P.congr_pos fun b hb => by rw [hn b hb,dist_self]
    rw [this,Lot.const] at hEpos
    exact hEpos.false
  -- all voters away from the comparator are at one midpoint
  have hmid (v) (hv : x.v v ≠ x.z a) : x.v v = midpoint ℝ (x.z a) (x.z b) := by
    apply eq_midpoint_of_dist_eq_half
    · rw [dist_comm,hR v hv,hrad b hb hba]; ring
    · rw [(T.sample hW hb hv).2,hR v hv,hrad b hb hba]; ring
  have hsup (v) (hv : x.v v ≠ x.z a) (c : C) : dist (x.v v) (x.z c) ≤ dist (x.v v) (x.z a) := by
    rw [(hmid v hv).trans (hmid u hu0).symm]
    exact x.comp u _ _ (hu c)
  have hfar (c) : dist (x.z a) (x.z c) ≤ 2*r := by
    linarith [hsup u hu0 c,dist_triangle_left (x.z a) (x.z c) (x.v u),hR u hu0]
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    have hPa : P.w a = 0 := le_antisymm (not_lt.mp hn) (P.nn a)
    have hE : P.E (fun b => dist (x.z a) (x.z b)) = 2*r := by
      rw [← P.const (2*r)]
      exact P.congr_pos fun b hb => hrad b hb fun h => hb.ne' (h ▸ hPa)
    have hcost : x.costBy W j ≤ x.costBy W a + z*(2*r) := by
      change W.E _ ≤ W.E _ + (W.E _) * _
      rw [← Lot.mul',← Lot.add]
      refine Lot.mono _ fun v => ?_
      by_cases hv : x.v v = x.z a
      · rw [bit_of hv,hv,dist_self]
        linarith [hfar j]
      · rw [bit_not hv]
        linarith [hsup v hv j]
    rw [hE] at h₁
    linarith
  · obtain ⟨v,hv⟩ := W.law.exists_of_pos hz'
    refine ⟨v,fun c => ?_⟩
    by_cases hca : c = a
    · rw [hca]; exact p.self v a
    · refine x.comp_rev v a c ?_
      rw [hv,dist_self]
      exact dist_pos.mpr fun h => hca (hi c h.symm)
  · intro v
    by_cases hv : x.v v = x.z a
    · left
      intro c
      by_cases hca : c = a
      · rw [hca]; exact p.self v a
      · refine x.comp_rev v a c ?_
        rw [hv,dist_self]
        exact dist_pos.mpr fun h => hca (hi c h.symm)
    · exact .inr fun b hb => (T.sample hW hb hv).1

end Voting
