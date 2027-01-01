import Voting.OneProfileRays
import Voting.Realize
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation

/-! Section 4.3. The compact set of hard realizations. A realization enters only through
its table of distances between voters and candidates. Either some lottery beats `D` on all
tables, or a law on finitely many tables is at least `D` for every candidate. -/
noncomputable section
open scoped Classical
open Finset Set
namespace Voting

/-- The weights of the lotteries on `J`. -/
def lotWeights (J : Type) [Fintype J] : Set (J → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}

theorem isCompact_lotWeights (J : Type) [Fintype J] : IsCompact (lotWeights J) := by
  apply (isCompact_Icc (a := (0 : J → ℝ)) (b := 1)).of_isClosed_subset
  · exact (isClosed_Ici (a := (0 : J → ℝ))).inter
      (isClosed_eq (show Continuous (fun p : J → ℝ => ∑ i, p i) by fun_prop) continuous_const)
  · intro p hp
    exact ⟨hp.1,fun i => (single_le_sum (f := p) (fun a _ => hp.1 a)
      (Finset.mem_univ i)).trans_eq hp.2⟩

/-- In finite dimension the convex hull of a compact set is compact. -/
theorem isCompact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x₀,hx₀⟩
  · simp
  let N := Module.finrank ℝ E + 1
  let F (y : (Fin N → ℝ) × (Fin N → E)) : E := ∑ i, y.1 i • y.2 i
  have hF : Continuous F := by unfold F; fun_prop
  have hK : IsCompact (lotWeights (Fin N) ×ˢ Set.pi Set.univ fun _ : Fin N => S) :=
    (isCompact_lotWeights _).prod (isCompact_univ_pi fun _ => hS)
  suffices convexHull ℝ S = F '' (lotWeights (Fin N) ×ˢ Set.pi Set.univ fun _ => S) from
    this ▸ hK.image hF
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ι,_,z,w,hz,hi,hw,ht,rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hc : Fintype.card ι ≤ Fintype.card (Fin N) := by
      rw [Fintype.card_fin]
      exact hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    have h0 (i) (h : i ∉ Set.range e) : Function.extend e w 0 i = 0 :=
      Function.extend_apply' _ _ _ h
    refine ⟨(Function.extend e w 0,Function.extend e z fun _ => x₀),⟨⟨fun i => ?_,?_⟩,?_⟩,?_⟩
    · by_cases h : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := h
        change 0 ≤ Function.extend e w 0 (e j)
        rw [e.injective.extend_apply]
        exact (hw j).le
      · exact (h0 i h).ge
    · rw [← ht]
      exact (Fintype.sum_of_injective e e.injective _ _ h0
        fun j => (e.injective.extend_apply _ _ _).symm).symm
    · intro i _
      change Function.extend e z (fun _ => x₀) i ∈ S
      by_cases h : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := h
        rw [e.injective.extend_apply]
        exact hz ⟨j,rfl⟩
      · rw [Function.extend_apply' _ _ _ h]
        exact hx₀
    · refine (Fintype.sum_of_injective e e.injective _ _ (fun i h => ?_) fun j => ?_).symm
      · change Function.extend e w 0 i • _ = 0
        rw [h0 i h,zero_smul]
      · change _ = Function.extend e w 0 (e j) • Function.extend e z (fun _ => x₀) (e j)
        rw [e.injective.extend_apply,e.injective.extend_apply]
  · rintro _ ⟨y,⟨hw,hz⟩,rfl⟩
    exact mem_convexHull_of_exists_fintype y.1 y.2 hw.1 hw.2 (fun i => hz i trivial) rfl

variable {V C B : Type} [Fintype V] [Fintype C] [Fintype B]

/-- Separation of a compact set of cost vectors from the vectors with all entries at
least `D`. The second alternative is equation (hard). -/
theorem lottery_or_law [Nonempty C] {S : Set (C → ℝ)} (hS : IsCompact S) (D : ℝ) :
    (∃ D' : ℝ, D' < D ∧ ∃ P : Lot C, ∀ y ∈ S, P.E y ≤ D') ∨
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : Lot Ω) (y : Ω → C → ℝ),
      (∀ ω, y ω ∈ S) ∧ ∀ c, D ≤ μ.E fun ω => y ω c := by
  rcases S.eq_empty_or_nonempty with rfl|⟨y₀,hy₀⟩
  · exact .inl ⟨D-1,by linarith,voters C,by simp⟩
  by_cases hd : Disjoint (convexHull ℝ S) {y : C → ℝ | ∀ c, D ≤ y c}
  · left
    have hcl : IsClosed {y : C → ℝ | ∀ c, D ≤ y c} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
    have hcv : Convex ℝ {y : C → ℝ | ∀ c, D ≤ y c} := by
      intro y hy z hz s t hs ht hst c
      change D ≤ s * y c + t * z c
      calc D = s*D + t*D := by rw [← add_mul,hst,one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hy c) hs)
          (mul_le_mul_of_nonneg_left (hz c) ht)
    obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ S)
      (isCompact_hull hS) hcv hcl hd
    let t (c : C) := f (Pi.single c 1)
    have hf (y : C → ℝ) : f y = ∑ c, t c * y c := by
      conv_lhs => rw [← univ_sum_single y,map_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [show Pi.single c (y c) = y c • (Pi.single c 1 : C → ℝ) by
        rw [← Pi.single_smul',smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]
    have hD : f (fun _ => D) = (∑ c, t c) * D := by rw [hf,sum_mul]
    have hv' := hv (fun _ => D) fun _ => le_rfl
    have ht (c) : 0 ≤ t c := by
      by_contra! hn
      let s := (f (fun _ => D) - v) / (-t c)
      have hs : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have := hv ((fun _ => D) + s • Pi.single c 1) fun b => by
        change D ≤ D + s * (Pi.single c 1 : C → ℝ) b
        by_cases hb : b = c
        · subst hb; simpa using hs
        · simp [Pi.single_eq_of_ne hb]
      rw [map_add,map_smul,smul_eq_mul] at this
      have he : s * t c = -(f (fun _ => D) - v) := by
        have := hn.ne
        unfold s; field_simp
      change v < f (fun _ => D) + s * t c at this
      linarith
    have hT : 0 < ∑ c, t c := by
      refine (sum_nonneg fun c _ => ht c).lt_of_ne fun h => ?_
      have h0 (c) : t c = 0 := (sum_eq_zero_iff_of_nonneg fun c _ => ht c).mp h.symm c
        (Finset.mem_univ c)
      have := hu y₀ (subset_convexHull ℝ S hy₀)
      rw [hf] at this
      rw [hf] at hv'
      simp only [h0,zero_mul,sum_const_zero] at this hv'
      linarith
    refine ⟨u / ∑ c, t c,(div_lt_iff₀ hT).mpr (by linarith),
      ⟨fun c => t c / ∑ c, t c,fun c => div_nonneg (ht c) hT.le,by
        rw [← sum_div,div_self hT.ne']⟩,fun y hy => ?_⟩
    have := hu y (subset_convexHull ℝ S hy)
    rw [Lot.E,le_div_iff₀ hT,sum_mul]
    refine le_trans (le_of_eq ?_) this.le
    rw [hf]
    exact sum_congr rfl fun c _ => by field_simp
  · right
    obtain ⟨y,hy,hyD⟩ := Set.not_disjoint_iff.mp hd
    obtain ⟨Ω,_,w,z,hw,ht,hz,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hy
    refine ⟨Ω,inferInstance,⟨w,hw,ht⟩,z,hz,fun c => ?_⟩
    have := hyD c
    rw [Finset.sum_apply] at this
    exact this

/-- The costs of a table of distances. -/
def tableCost (W : Lot V) (M : V → C → ℝ) (c : C) := W.E fun v => M v c

omit [Fintype C] in
theorem continuous_tableCost (W : Lot V) (c : C) :
    Continuous fun M : V → C → ℝ => tableCost W M c := by
  unfold tableCost Lot.E
  fun_prop

variable {W : Lot V} {p : Profile V C} {I : Set ℝ} {D : ℝ}

/-- Every contest has a voter of positive weight on each side. -/
def Contested (p : Profile V C) := ∀ i j, ∃ v, p.pref v i j

omit [Fintype V] [Fintype C] in
def Scene.scale {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : Scene p X) (r : ℝ) :
    Scene p X where
  v i := r • x.v i
  z c := r • x.z c
  comp i b c h := by
    rw [dist_smul₀,dist_smul₀]
    exact mul_le_mul_of_nonneg_left (x.comp i b c h) (norm_nonneg r)

omit [Fintype C] in
/-- A guarantee passes to limits of tables. -/
theorem AcrossBy.closure {f : B → C} {hf : Function.Injective f} {Q : Lot B}
    (h : AcrossBy W I D (p.pull f hf) Q) {M : V → C → ℝ} (hM : M ∈ closure (lpTables I p))
    (b : B) : Q.E (fun b => tableCost W M (f b)) ≤ D * tableCost W M (f b) := by
  have hc : IsClosed {M : V → C → ℝ |
      Q.E (fun b => tableCost W M (f b)) ≤ D * tableCost W M (f b)} := by
    refine isClosed_le ?_ ((continuous_tableCost W _).const_mul D)
    unfold Lot.E
    exact continuous_finsetSum _ fun b _ => (continuous_tableCost W _).const_mul _
  refine closure_minimal ?_ hc hM
  rintro M ⟨s,hs,d,x,hx⟩
  have := h s hs d (x.pull f hf) b
  have e : M = fun v c => dist (x.v v) (x.z c) := funext fun v => funext fun c => (hx v c).symm
  subst e
  exact this

/-- The tables with comparator `a`, normalized to unit cost. -/
def hardTables (I : Set ℝ) (W : Lot V) (p : Profile V C) (a : C) : Set (V → C → ℝ) :=
  {M | M ∈ closure (lpTables I p) ∧ tableCost W M a = 1}

theorem isCompact_hardTables [Nonempty V] [Nonempty C] {α β : ℝ} (hα : 1 < α)
    (hW : ∀ v, 0 < W.w v) (hp : Contested p) (a : C) : IsCompact (hardTables (Icc α β) W p a) := by
  let m := ∑ v, 1 / W.w v
  have hm (v) : 1 / W.w v ≤ m := single_le_sum (f := fun v => 1 / W.w v)
    (fun v _ => (one_div_pos.mpr (hW v)).le) (Finset.mem_univ v)
  have hcl : IsClosed (hardTables (Icc α β) W p a) :=
    isClosed_closure.inter (isClosed_eq (continuous_tableCost W a) continuous_const)
  refine (isCompact_Icc (a := (0 : V → C → ℝ)) (b := fun _ _ => 3*m)).of_isClosed_subset hcl ?_
  rintro M ⟨hM,h1⟩
  obtain ⟨X,_,_,_,x,hx⟩ := closure_convex hα hM
  have ha (v) : M v a ≤ m := by
    refine le_trans ?_ (hm v)
    rw [le_div_iff₀ (hW v),mul_comm,← h1]
    exact single_le_sum (f := fun v => W.w v * M v a)
      (fun v _ => mul_nonneg (W.nn v) (by rw [← hx]; exact dist_nonneg)) (Finset.mem_univ v)
  refine ⟨fun v c => by rw [← hx]; exact dist_nonneg,fun v c => ?_⟩
  obtain ⟨u,hu⟩ := hp c a
  have h₁ := x.comp u _ _ hu
  have h₂ := dist_triangle4 (x.v v) (x.z a) (x.v u) (x.z c)
  rw [dist_comm (x.z a)] at h₂
  simp only [hx] at h₁ h₂
  change M v c ≤ 3*m
  linarith [ha u,ha v]

/-- It suffices to check the normalized tables. -/
theorem across_of_hardTables {D : ℝ} {P : Lot C} (hW : ∀ v, 0 < W.w v) (hp : Contested p)
    (h : ∀ a, ∀ M ∈ hardTables I W p a, P.E (tableCost W M) ≤ D) : AcrossBy W I D p P := by
  intro s hs d x a
  rcases (x.costBy_nn (W := W) a).eq_or_lt with h0|hc
  · have hv (v) : dist (x.v v) (x.z a) = 0 := W.zero_of_E (fun _ => dist_nonneg) h0.symm (hW v)
    have hz (c) : x.costBy W c = 0 := by
      obtain ⟨u,hu⟩ := hp c a
      have h₁ := x.comp u _ _ hu
      rw [hv] at h₁
      have h₂ : x.z c = x.z a := (dist_le_zero.mp h₁).symm.trans (dist_eq_zero.mp (hv u))
      change W.E (fun v => dist (x.v v) (x.z c)) = 0
      simp only [h₂,hv,Lot.const]
    rw [P.congr hz,Lot.const,hz,mul_zero]
  · let r := (x.costBy W a)⁻¹
    have hr : 0 < r := inv_pos.mpr hc
    let M (v : V) (c : C) := dist ((x.scale r).v v) ((x.scale r).z c)
    have he (c) : tableCost W M c = r * x.costBy W c := by
      change W.E (fun v => dist (r • x.v v) (r • x.z c)) = _
      simp only [dist_smul₀,Real.norm_of_nonneg hr.le]
      exact W.mul r _
    have := h a M ⟨subset_closure ⟨s,hs,d,x.scale r,fun _ _ => rfl⟩,by
      rw [he]; exact inv_mul_cancel₀ hc.ne'⟩
    rw [P.congr he,Lot.mul] at this
    exact (inv_mul_le_iff₀ hc).mp this |>.trans_eq (mul_comm _ _)

end Voting
