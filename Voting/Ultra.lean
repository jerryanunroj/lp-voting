import Voting.UniformConvex
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.Normed.Group.SeparationQuotient

/-! Appendix C. The ultraproduct of a sequence of normed spaces, namely the
bounded sequences modulo those whose norms tend to zero along the ultrafilter. -/
noncomputable section
open Filter Topology
namespace Voting

variable (U : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)]
  [∀ k, NormedSpace ℝ (E k)]

namespace Ultra
variable {E}

/-- Bounded along the ultrafilter. -/
def Bdd (x : ∀ k, E k) : Prop := ∃ M : ℝ, ∀ᶠ k in U, ‖x k‖ ≤ M

/-- The limit of the norms along the ultrafilter. -/
def size (x : ∀ k, E k) : ℝ := limUnder (U : Filter ℕ) fun k => ‖x k‖

variable {U} {x y : ∀ k, E k}

omit [∀ k, NormedSpace ℝ (E k)] in
theorem tendsto_size (h : Bdd U x) : Tendsto (fun k => ‖x k‖) U (𝓝 (size U x)) := by
  obtain ⟨M,hM⟩ := h
  have hmem : Set.Icc 0 M ∈ U.map fun k => ‖x k‖ :=
    hM.mono fun k hk => ⟨norm_nonneg _,hk⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  exact tendsto_nhds_limUnder ⟨a,ha⟩

omit [∀ k, NormedSpace ℝ (E k)] in
theorem Bdd.zero : Bdd U fun k => (0 : E k) := ⟨0,.of_forall fun k => by simp⟩

omit [∀ k, NormedSpace ℝ (E k)] in
theorem Bdd.add (hx : Bdd U x) (hy : Bdd U y) : Bdd U fun k => x k + y k := by
  obtain ⟨M,hM⟩ := hx
  obtain ⟨N,hN⟩ := hy
  exact ⟨M + N,(hM.and hN).mono fun k h => (norm_add_le _ _).trans (add_le_add h.1 h.2)⟩

theorem Bdd.smul_of {c : ℕ → ℝ} {r : ℝ} (hc : Tendsto c U (𝓝 r)) (hx : Bdd U x) :
    Bdd U fun k => c k • x k := by
  obtain ⟨M,hM⟩ := hx
  refine ⟨(|r| + 1) * M,?_⟩
  filter_upwards [hM,hc.abs.eventually_le_const (lt_add_one |r|)] with k hk hck
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hck hk (norm_nonneg _) (by positivity)

omit [∀ k, NormedSpace ℝ (E k)] in
theorem Bdd.neg (hx : Bdd U x) : Bdd U fun k => - x k := by
  obtain ⟨M,hM⟩ := hx
  exact ⟨M,hM.mono fun k hk => (norm_neg (x k)).trans_le hk⟩

variable (U E) in
/-- The sequences that are bounded along the ultrafilter. -/
def bounded : Submodule ℝ (∀ k, E k) where
  carrier := {x | Bdd U x}
  zero_mem' := Bdd.zero
  add_mem' hx hy := Bdd.add hx hy
  smul_mem' r _ hx := Bdd.smul_of (tendsto_const_nhds (x := r)) hx

variable (U E) in
/-- The bounded sequences as a type of their own, with the limit of the norms as seminorm. -/
def BddSeq : Type := bounded U E

instance : AddCommGroup (BddSeq U E) := inferInstanceAs (AddCommGroup (bounded U E))
instance : Module ℝ (BddSeq U E) := inferInstanceAs (Module ℝ (bounded U E))
instance : Norm (BddSeq U E) := ⟨fun x => size U x.1⟩

theorem seq_tendsto (x : BddSeq U E) : Tendsto (fun k => ‖x.1 k‖) U (𝓝 ‖x‖) := tendsto_size x.2

theorem seq_core : SeminormedSpace.Core ℝ (BddSeq U E) where
  norm_nonneg x := ge_of_tendsto' (seq_tendsto x) fun _ => norm_nonneg _
  norm_smul r x := tendsto_nhds_unique (seq_tendsto (r • x))
    (((seq_tendsto x).const_mul ‖r‖).congr fun k => (norm_smul r (x.1 k)).symm)
  norm_triangle x y := le_of_tendsto_of_tendsto' (seq_tendsto (x + y))
    ((seq_tendsto x).add (seq_tendsto y)) fun k => norm_add_le (x.1 k) (y.1 k)

instance : SeminormedAddCommGroup (BddSeq U E) := SeminormedAddCommGroup.ofCore seq_core
instance : NormedSpace ℝ (BddSeq U E) := ⟨fun r x => (seq_core.norm_smul r x).le⟩

end Ultra

/-- The ultraproduct of the spaces `E k` along `U`. -/
def Ultra (U : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, NormedAddCommGroup (E k)]
    [∀ k, NormedSpace ℝ (E k)] : Type := SeparationQuotient (Ultra.BddSeq U E)
instance : NormedAddCommGroup (Ultra U E) :=
  inferInstanceAs (NormedAddCommGroup (SeparationQuotient (Ultra.BddSeq U E)))
instance : NormedSpace ℝ (Ultra U E) :=
  inferInstanceAs (NormedSpace ℝ (SeparationQuotient (Ultra.BddSeq U E)))

namespace Ultra
variable {E}

/-- A bounded sequence as an element of `BddSeq`. -/
def Bdd.seq {U : Ultrafilter ℕ} {x : ∀ k, E k} (h : Bdd U x) : BddSeq U E := ⟨x,h⟩

/-- The class of a bounded sequence. -/
def cls : BddSeq U E →ₗ[ℝ] Ultra U E :=
  (SeparationQuotient.mkCLM ℝ (BddSeq U E)).toLinearMap

open Classical in
/-- The point given by a sequence that is bounded along the ultrafilter, and
zero for the other sequences. -/
def mk (x : ∀ k, E k) : Ultra U E := if h : Bdd U x then cls U h.seq else 0

variable {U} {x y : ∀ k, E k}

theorem norm_cls (x : BddSeq U E) : ‖cls U x‖ = ‖x‖ := SeparationQuotient.norm_mk x
theorem mk_of (h : Bdd U x) : mk U x = cls U h.seq := dite_eq_left h
theorem mk_of_not (h : ¬ Bdd U x) : mk U x = 0 := dite_eq_right h
theorem tendsto_norm (h : Bdd U x) : Tendsto (fun k => ‖x k‖) U (𝓝 ‖mk U x‖) := by
  rw [mk_of h,norm_cls]
  exact seq_tendsto h.seq
theorem exists_rep (z : Ultra U E) : ∃ x : ∀ k, E k, Bdd U x ∧ mk U x = z := by
  obtain ⟨⟨x,h⟩,hx⟩ := SeparationQuotient.surjective_mk z
  exact ⟨x,h,(mk_of h).trans hx⟩
theorem mk_zero : mk U (fun k => (0 : E k)) = 0 :=
  (mk_of Bdd.zero).trans (map_zero (cls U))
theorem mk_add (hx : Bdd U x) (hy : Bdd U y) :
    mk U (fun k => x k + y k) = mk U x + mk U y := by
  rw [mk_of hx,mk_of hy,← map_add]
  exact mk_of (hx.add hy)
theorem mk_neg : mk U (fun k => - x k) = - mk U x := by
  by_cases hx : Bdd U x
  · rw [mk_of hx,← map_neg]
    exact mk_of hx.neg
  · rw [mk_of_not hx,neg_zero]
    exact mk_of_not fun h => hx (by simpa only [neg_neg] using h.neg)
theorem mk_sub (hx : Bdd U x) (hy : Bdd U y) :
    mk U (fun k => x k - y k) = mk U x - mk U y := by
  simp only [sub_eq_add_neg]
  rw [mk_add hx hy.neg,mk_neg]
omit [∀ k, NormedSpace ℝ (E k)] in
theorem Bdd.sub (hx : Bdd U x) (hy : Bdd U y) : Bdd U fun k => x k - y k := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
theorem tendsto_dist (hx : Bdd U x) (hy : Bdd U y) :
    Tendsto (fun k => ‖x k - y k‖) U (𝓝 ‖mk U x - mk U y‖) := by
  rw [← mk_sub hx hy]
  exact tendsto_norm (hx.sub hy)
theorem mk_eq_iff (hx : Bdd U x) (hy : Bdd U y) :
    mk U x = mk U y ↔ Tendsto (fun k => ‖x k - y k‖) U (𝓝 0) := by
  have h := tendsto_dist hx hy
  rw [← sub_eq_zero,← norm_eq_zero]
  exact ⟨fun h0 => h0 ▸ h,fun h0 => tendsto_nhds_unique h h0⟩
theorem mk_smul {c : ℕ → ℝ} {r : ℝ} (hc : Tendsto c U (𝓝 r)) (hx : Bdd U x) :
    mk U (fun k => c k • x k) = r • mk U x := by
  have hr : Bdd U fun k => r • x k := .smul_of tendsto_const_nhds hx
  have h : mk U (fun k => r • x k) = r • mk U x := by
    rw [mk_of hx,← map_smul]
    exact mk_of hr
  rw [← h,mk_eq_iff (.smul_of hc hx) hr]
  have h0 : Tendsto (fun k => |c k - r| * ‖x k‖) U (𝓝 (|r - r| * ‖mk U x‖)) :=
    (hc.sub_const r).abs.mul (tendsto_norm hx)
  rw [sub_self,abs_zero,zero_mul] at h0
  exact h0.congr fun k => by rw [← sub_smul,norm_smul,Real.norm_eq_abs]
theorem mk_congr (h : ∀ᶠ k in U, x k = y k) : mk U x = mk U y := by
  have tr {x y : ∀ k, E k} (h : ∀ᶠ k in U, x k = y k) (hx : Bdd U x) : Bdd U y := by
    obtain ⟨M,hM⟩ := hx
    exact ⟨M,(hM.and h).mono fun k hk => hk.2 ▸ hk.1⟩
  by_cases hx : Bdd U x
  · rw [mk_eq_iff hx (tr h hx)]
    exact tendsto_const_nhds.congr' (h.mono fun k hk => by simp [hk])
  · rw [mk_of_not hx,mk_of_not fun hy => hx (tr (h.mono fun _ => Eq.symm) hy)]

/-- A unit vector of the ultraproduct is given by a sequence of vectors of norm at most one. -/
theorem exists_unit_rep (z : Ultra U E) (hz : ‖z‖ = 1) :
    ∃ x : ∀ k, E k, Bdd U x ∧ mk U x = z ∧ ∀ k, ‖x k‖ ≤ 1 := by
  obtain ⟨x,hx,rfl⟩ := exists_rep z
  have hn := tendsto_norm hx
  rw [hz] at hn
  have hc : Tendsto (fun k => ‖x k‖⁻¹) U (𝓝 1) := by simpa using hn.inv₀ one_ne_zero
  refine ⟨fun k => ‖x k‖⁻¹ • x k,.smul_of hc hx,by rw [mk_smul hc hx,one_smul],fun k => ?_⟩
  rw [norm_smul,norm_inv,norm_norm]
  exact inv_mul_le_one

/-- A common modulus of convexity makes the ultraproduct strictly convex. -/
theorem strictly_convex (h : Modulus E) : StrictConvexSpace ℝ (Ultra U E) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun z w hz hw hne hs => ?_
  obtain ⟨x,hx,rfl,hx1⟩ := exists_unit_rep z hz
  obtain ⟨y,hy,rfl,hy1⟩ := exists_unit_rep w hw
  have hpos : 0 < ‖mk U x - mk U y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ,hδ,H⟩ := h _ (half_pos hpos)
  have hsum : Tendsto (fun k => ‖x k + y k‖) U (𝓝 2) := by
    rw [← hs,← mk_add hx hy]
    exact tendsto_norm (hx.add hy)
  have hfar := (tendsto_dist hx hy).eventually_const_le (half_lt_self hpos)
  have := le_of_tendsto hsum (hfar.mono fun k hk => H k _ _ (hx1 k) (hy1 k) hk)
  linarith

end Ultra
end Voting
