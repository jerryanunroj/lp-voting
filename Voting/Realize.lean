import Voting.Ultra
import Voting.Model

/-! Limits of realizations with the same finite sets of voters and candidates.
A limit of the distances between voters and candidates is realized in a strictly
convex space, whatever the dimensions and the exponents along the sequence. -/
noncomputable section
open Set Filter Topology
namespace Voting

/-- A realization with the prescribed distances in some strictly convex space. -/
def ConvexTable {V C : Type} (p : Profile V C) (M : V → C → ℝ) : Prop :=
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : StrictConvexSpace ℝ X)
    (x : Scene p X), ∀ v c, dist (x.v v) (x.z c) = M v c

/-- The tables of distances between voters and candidates in `ℓ_s^d`, for `s ∈ I`. -/
def lpTables {V C : Type} (I : Set ℝ) (p : Profile V C) : Set (V → C → ℝ) :=
  {M | ∃ s ∈ I, ∃ (d : ℕ) (x : Scene p (Space s d)), ∀ v c, dist (x.v v) (x.z c) = M v c}

/-- A limit of tables of `ℓ_s^d` with `s ∈ [a,b]` is realized in the ultraproduct. -/
theorem closure_convex {V C : Type} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
    {a b : ℝ} (ha : 1 < a) {p : Profile V C} {M : V → C → ℝ}
    (hM : M ∈ closure (lpTables (Icc a b) p)) : ConvexTable p M := by
  obtain ⟨T,hT,hlim⟩ := mem_closure_iff_seq_limit.mp hM
  choose s hs d x hx using hT
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have lim (v : V) (c : C) :
      Tendsto (fun k => dist ((x k).v v) ((x k).z c)) U (𝓝 (M v c)) := by
    simp only [hx]
    exact (((continuous_apply_apply v c).tendsto M).comp hlim).mono_left
      Nat.hyperfilter_le_atTop
  let c₀ : C := Classical.arbitrary C
  let v₀ : V := Classical.arbitrary V
  let E : ℕ → Type := fun k => Space (s k) (d k)
  let f : V → ∀ k, E k := fun v k => (x k).v v - (x k).z c₀
  let g : C → ∀ k, E k := fun c k => (x k).z c - (x k).z c₀
  have hf (v : V) : Ultra.Bdd U (f v) := by
    refine ⟨M v c₀ + 1,((lim v c₀).eventually_le_const (lt_add_one _)).mono fun k hk => ?_⟩
    exact (dist_eq_norm ((x k).v v) ((x k).z c₀)).symm.trans_le hk
  have hg (c : C) : Ultra.Bdd U (g c) := by
    refine ⟨M v₀ c + M v₀ c₀ + 1,(((lim v₀ c).add (lim v₀ c₀)).eventually_le_const
      (lt_add_one _)).mono fun k hk => ?_⟩
    exact ((dist_eq_norm ((x k).z c) ((x k).z c₀)).symm.trans_le
      (dist_triangle_left _ _ ((x k).v v₀))).trans hk
  have hd (v : V) (c : C) : dist (Ultra.mk U (f v)) (Ultra.mk U (g c)) = M v c := by
    rw [dist_eq_norm]
    refine tendsto_nhds_unique (Ultra.tendsto_dist (hf v) (hg c)) ((lim v c).congr fun k => ?_)
    rw [dist_eq_norm]
    exact congrArg norm (sub_sub_sub_cancel_right ((x k).v v) ((x k).z c) ((x k).z c₀)).symm
  refine ⟨Ultra U E,inferInstance,inferInstance,Ultra.strictly_convex (lp_modulus ha s d hs),
    ⟨fun v => Ultra.mk U (f v),fun c => Ultra.mk U (g c),fun v c c' h => ?_⟩,hd⟩
  rw [hd,hd]
  exact le_of_tendsto_of_tendsto' (lim v c) (lim v c') fun k => (x k).comp v c c' h

end Voting
