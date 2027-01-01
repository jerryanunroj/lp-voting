import Voting.Choices

/-! Section 4.1. The two nonnegative terms of the slack identity. All distances are
multiplied by a common positive scale, chosen later.
The voters have weights `W`. -/
noncomputable section
namespace Voting
open Sample Choice
variable {V C X : Type} [Fintype V] [Fintype C]
    {p : Profile V C} [MetricSpace X]

structure Trial (p : Profile V C) (X : Type) [MetricSpace X] where
  W : Lot V
  x : Scene p X
  a : C
  P : Lot C
  Q : Lot (Choice p)
  L : ℝ
  hl : 0 < L
  flow : GoodBy W P Q L a
  z : ℝ
  hz : 0 < z

namespace Trial
variable (t : Trial p X)
abbrev law := draws t.W t.P t.Q
def rad (j : C) := t.z * dist (t.x.z t.a) (t.x.z j)
def r (v : V) := 2 * t.z * dist (t.x.v v) (t.x.z t.a)
def Y (v : V) (j : C) := t.z * (dist (t.x.v v) (t.x.z j) - dist (t.x.v v) (t.x.z t.a))
def slackCost := t.z * ((1 + 2 * t.L) * t.x.costBy t.W t.a - t.P.E (t.x.costBy t.W))
/-- A fixed rescaling for each limiting benchmark, also valid below two. -/
def σ := (1 + 1 / t.L) * t.slackCost
def M := 2 * t.z * t.x.costBy t.W t.a
def g (w : Sample p) := t.rad (s w) - t.Y (v w) (b w)
def h (w : Sample p) := t.r (v w) - t.rad (c w) + t.rad (f w)
def err (w : Sample p) := t.g w + t.h w
theorem rad_nn (j) : 0 ≤ t.rad j := mul_nonneg t.hz.le dist_nonneg
theorem r_nn (i) : 0 ≤ t.r i := mul_nonneg (mul_nonneg (by norm_num) t.hz.le) dist_nonneg
@[simp] theorem rad_a : t.rad t.a = 0 := by simp [rad]

theorem above (i j) : t.Y i j ≤ t.rad j := by
  exact mul_le_mul_of_nonneg_left
    (by linarith [dist_triangle (t.x.v i) (t.x.z t.a) (t.x.z j)]) t.hz.le
theorem below (i j) : t.rad j ≤ t.Y i j + t.r i := by
  have hh : dist (t.x.z t.a) (t.x.z j) ≤
      dist (t.x.v i) (t.x.z j) + dist (t.x.v i) (t.x.z t.a) := by
    linarith [dist_triangle (t.x.z t.a) (t.x.v i) (t.x.z j),
      dist_comm (t.x.z t.a) (t.x.v i)]
  unfold rad Y r
  linarith [mul_le_mul_of_nonneg_left hh t.hz.le]

theorem rank {i j k} (hk : p.pref i j k) : t.Y i j ≤ t.Y i k :=
  mul_le_mul_of_nonneg_left (by linarith [t.x.comp i j k hk]) t.hz.le

theorem gn (w) : 0 ≤ t.g w :=
  sub_nonneg.mpr ((t.rank (bs w)).trans (t.above _ _))
theorem hn (w) : 0 ≤ t.h w := by
  unfold h
  linarith [t.below (v w) (c w),t.above (v w) (f w),t.rank (cf w)]
theorem en (w) : 0 ≤ t.err w := add_nonneg (t.gn w) (t.hn w)
theorem gerr (w) : t.g w ≤ t.err w := le_add_of_nonneg_right (t.hn w)
theorem herr (w) : t.h w ≤ t.err w := le_add_of_nonneg_left (t.gn w)
theorem cg (w) : t.Y (v w) (c w) + t.r (v w) - t.rad (c w) ≤ t.err w := by
  apply le_trans _ (t.herr w)
  unfold h
  linarith [t.rank (cf w),t.above (v w) (f w)]
theorem fg (w) : t.rad (f w) - t.Y (v w) (f w) ≤ t.err w := by
  apply le_trans _ (t.herr w)
  unfold h
  linarith [t.rank (cf w),t.below (v w) (c w)]
theorem sg (w) : t.rad (s w) - t.Y (v w) (s w) ≤ t.err w := by
  apply le_trans _ (t.gerr w)
  unfold g
  linarith [t.rank (bs w)]

theorem E_v (F : V → ℝ) : t.law.E (fun w => F (v w)) = t.W.E F := by
  simp only [law,draw_E,v,Lot.const]
theorem E_b (F : C → ℝ) : t.law.E (fun w => F (b w)) = t.P.E F := by
  simp only [law,draw_E,b,Lot.const]
theorem prob_v (A : V → Prop) : t.law.law (fun w => A (v w)) = t.W.law A :=
  t.E_v (fun i => bit (A i))
theorem prob_b (A : C → Prop) : t.law.law (fun w => A (b w)) = t.P.law A :=
  t.E_b (fun j => bit (A j))

theorem E_r : t.law.E (fun w => t.r (v w)) = t.M := by
  rw [t.E_v]
  unfold r
  rw [Lot.mul]
  rfl
theorem E_Y : t.law.E (fun w => t.Y (v w) (b w)) =
    t.z * (t.P.E (t.x.costBy t.W) - t.x.costBy t.W t.a) := by
  simp only [law,draw_E,v,b,Lot.const]
  rw [Lot.swap]
  unfold Y
  simp only [Lot.mul,Lot.sub,Lot.const,Scene.costBy]
  rfl

/-- The two slacks account for the whole cost difference, even at
zero comparator cost. All radii and losses are scaled by z. -/
theorem slack : t.law.E t.g + t.L * t.law.E t.h = t.slackCost := by
  have he := t.flow.integrate t.rad
  rw [t.rad_a,neg_zero] at he
  unfold G at he
  simp only [Lot.sub,Lot.mul] at he
  unfold g h
  simp only [Lot.sub,Lot.add]
  rw [t.E_r,t.E_Y]
  unfold M slackCost
  linarith

theorem slack_nn : 0 ≤ t.slackCost := by
  rw [← t.slack]
  exact add_nonneg (t.law.ge t.gn) (mul_nonneg t.hl.le (t.law.ge t.hn))
theorem scaled : t.slackCost ≤ t.σ := by
  rw [σ,add_mul,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (div_pos one_pos t.hl).le t.slack_nn)
theorem E_err : t.law.E t.err ≤ t.σ := by
  have eg : t.law.E t.g ≤ t.slackCost := by
    linarith [t.slack,mul_nonneg t.hl.le (t.law.ge t.hn)]
  have eh : t.law.E t.h ≤ 1 / t.L * t.slackCost := by
    rw [one_div,le_inv_mul_iff₀ t.hl]
    linarith [t.slack,t.law.ge t.gn]
  unfold err
  rw [Lot.add]
  rw [σ,add_mul,one_mul]
  exact add_le_add eg eh

theorem independent (A : C → ℝ) (B : V → ℝ) :
    t.law.E (fun w => A (b w) * B (v w)) =
    t.law.E (fun w => A (b w)) * t.law.E (fun w => B (v w)) := by
  rw [t.E_b,t.E_v]
  simp only [law,draw_E,b,v,Lot.const,Lot.mul',Lot.mul]

theorem labels (g : C → ℝ) :
    t.L*t.law.E (fun w => g (c w)) = t.law.E (fun w => g (s w)) +
      t.L*t.law.E (fun w => g (f w)) - g t.a := by
  have he := t.flow.integrate g
  unfold G at he
  simp only [Lot.sub,Lot.mul] at he
  linarith

end Trial

/-- Lemma 4. A mixed policy is evaluated after the independent voter
and candidate draws. The type of the policy enforces both comparisons. -/
theorem metric_certificateBy {W : Lot V} {L : ℝ} (hL : 0 < L) {a : C} {P : Lot C} :
    AgainstBy W (1+2*L) p P a ↔ ∃ Q : Lot (Choice p), Choice.GoodBy W P Q L a := by
  refine ⟨Choice.exists_goodBy,?_⟩
  rintro ⟨Q,hQ⟩ X _ x
  let t : Trial p X := ⟨W,x,a,P,Q,L,hL,hQ,1,one_pos⟩
  simpa only [t,Trial.slackCost,one_mul,sub_nonneg] using t.slack_nn

theorem metric_certificate [Nonempty V] {L : ℝ} (hL : 0 < L) {a : C} {P : Lot C} :
    Against (1+2*L) p P a ↔ ∃ Q : Lot (Choice p), Choice.Good P Q L a :=
  metric_certificateBy hL

end Voting
