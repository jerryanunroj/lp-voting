import Voting.Move
import Voting.CompactWeights
import Voting.Hereditary

/-! Section 3.6. One mixture for all elections. The costs of the lotteries
`P^(0),…,P^(T),Q`, divided by `D SC(a_0)`, form a vector. In every limit its first nonzero
entry is negative, and compactness gives weights that work for all elections. -/
noncomputable section
open Filter Topology Set
namespace Voting

namespace Lot
variable {ι C : Type} [Fintype ι] [Fintype C]

/-- The mixture of the lotteries `R i` with the weights `w`. -/
def blend (w : Lot ι) (R : ι → Lot C) : Lot C where
  w a := ∑ i, w.w i * (R i).w a
  nn a := Finset.sum_nonneg fun i _ => mul_nonneg (w.nn i) ((R i).nn a)
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,Lot.total,mul_one]

theorem blend_E (w : Lot ι) (R : ι → Lot C) (f : C → ℝ) :
    (w.blend R).E f = ∑ i, w.w i * (R i).E f := by
  simp only [E,blend,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm
end Lot

theorem Law.exists_le_sum {Ω C : Type} (P : Law Ω) (K : Finset C) (A : C → Ω → Prop) :
    P (fun w => ∃ c ∈ K, A c w) ≤ ∑ c ∈ K, P (A c) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.sum_insert ha]
    refine (P.cover (B := fun w => ∃ c ∈ K, A c w) (fun w hw => ?_)).trans
      (add_le_add_right ih _)
    simpa using hw

namespace Slices

/-- Uniform weights for a bounded family of vectors `X a` with errors `ε a`. If in every
limit with vanishing error the first nonzero entry is negative, then some positive weights
give a weighted sum below a fixed negative number whenever the error is small. -/
theorem uniform_weights {R : Type*} {n : ℕ} {ε : R → ℝ} {X : R → Fin (n+1) → ℝ}
    {l u : Fin (n+1) → ℝ} (he : ∀ a, 0 ≤ ε a) (hb : ∀ a, X a ∈ Icc l u)
    (hs : ∀ (f : ℕ → R) (y : Fin (n+1) → ℝ), Tendsto (ε ∘ f) atTop (𝓝 0) →
      Tendsto (X ∘ f) atTop (𝓝 y) → ∃ i, y i < 0 ∧ ∀ j, j < i → y j = 0) :
    ∃ w : Lot (Fin (n+1)), (∀ i, 0 < w.w i) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ a, ε a < b → ∑ i, w.w i * X a i ≤ -b := by
  let S : Set (Fin (n+1) → ℝ) := {y | ((0:ℝ),y) ∈ closure (range fun a => (ε a,X a))}
  have mem {y} : y ∈ S ↔ ∃ f : ℕ → R, Tendsto (ε ∘ f) atTop (𝓝 0) ∧
      Tendsto (X ∘ f) atTop (𝓝 y) := by
    change ((0:ℝ),y) ∈ closure _ ↔ _
    rw [mem_closure_iff_seq_limit]
    constructor
    · rintro ⟨z,hz,ht⟩
      choose f hf using hz
      obtain rfl : (fun n => (ε (f n),X (f n))) = z := funext hf
      exact ⟨f,ht.fst_nhds,ht.snd_nhds⟩
    · rintro ⟨f,hf,hx⟩
      exact ⟨_,fun n => ⟨f n,rfl⟩,hf.prodMk_nhds hx⟩
  have hS : IsCompact S := by
    refine (isCompact_Icc (a := l) (b := u)).of_isClosed_subset
      (isClosed_closure.preimage (continuous_const.prodMk continuous_id)) fun y hy => ?_
    obtain ⟨f,_,ht⟩ := mem.mp hy
    exact isClosed_Icc.mem_of_tendsto ht (.of_forall fun n => hb (f n))
  obtain ⟨w,hw,ht,hl⟩ := finite_weights hS (fun i y => y i) continuous_apply fun y hy => by
    obtain ⟨f,hf,hx⟩ := mem.mp hy
    exact hs f y hf hx
  refine ⟨⟨w,fun i => (hw i).le,ht⟩,hw,?_⟩
  by_contra! hn
  choose f hf hu using fun n => hn (eta n) (eta_pos n)
  have h0 : Tendsto (ε ∘ f) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds eta_zero
      (fun n => he (f n)) (fun n => (hf n).le)
  obtain ⟨y,_,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq (x := X ∘ f) (fun n => hb (f n))
  refine (hl y (mem.mpr ⟨f ∘ φ,h0.comp hφ.tendsto_atTop,hy⟩)).not_ge ?_
  have hc : Continuous fun y : Fin (n+1) → ℝ => ∑ i, w i * y i := by fun_prop
  have h1 := le_of_tendsto_of_tendsto (eta_zero.comp hφ.tendsto_atTop).neg
    ((hc.tendsto y).comp hy) (.of_forall fun n => (hu (φ n)).le)
  rwa [neg_zero] at h1

end Slices

variable {V C : Type} [Fintype V] [Nonempty V] {p : Profile V C}

/-- The choices in the construction of the rule for one profile: the sets of survivors, a
committee `K ⊆ J_T` with at most `M` members to which at most a share `ε` of the voters
object in favor of any `a ∈ J_T`, a lottery on each `J_t` that guarantees `Y` in all
metric spaces, and a lottery on `K` that guarantees `G` in `ℓ_s` for all `s ∈ I`. -/
structure Slate (p : Profile V C) (I : Set ℝ) (T M : ℕ) (ε Y G : ℝ) where
  s : Survivors p T
  K : Finset C
  sub : K ⊆ s.J (Fin.last T)
  small : K.card ≤ M
  object : ∀ a ∈ s.J (Fin.last T), (voters V).law (p.Objects K a) ≤ ε
  P : ∀ t, Lot (s.J t)
  metric : ∀ t, General Y (p.restrict (s.J t)) (P t)
  Q : Lot K
  gain : Across I G (p.restrict K) Q

namespace Slate
variable {I : Set ℝ} {T M : ℕ} {ε Y G : ℝ} (S : Slate p I T M ε Y G)

section
variable [Fintype C]

/-- The lotteries `P^(0),…,P^(T),Q`, extended by zero to all candidates. -/
def lots : Fin (T+2) → Lot C :=
  Fin.snoc (α := fun _ => Lot C) (fun t => (S.P t).push Subtype.val) (S.Q.push Subtype.val)

/-- The rule `w_0 P^(0) + ⋯ + w_T P^(T) + w_{T+1} Q`. -/
def rule (w : Lot (Fin (T+2))) : Lot C := w.blend S.lots

theorem lots_metric (t : Fin (T+1)) (f : C → ℝ) :
    (S.lots t.castSucc).E f = (S.P t).E fun a => f a.val := by
  rw [lots,Fin.snoc_castSucc,Lot.push_E]
theorem lots_last (f : C → ℝ) :
    (S.lots (Fin.last (T+1))).E f = S.Q.E fun a => f a.val := by
  rw [lots,Fin.snoc_last,Lot.push_E]
end

/-- Some member of the committee costs at most `4M` times as much as `a ∈ J_T`. -/
theorem friend (hε : ε ≤ 1/2) {X : Type} [MetricSpace X] (x : Scene p X) {a : C}
    (ha : a ∈ S.s.J (Fin.last T)) : ∃ c ∈ S.K, x.cost c ≤ 4*M*x.cost a := by
  have h1 : 1/2 ≤ (voters V).law fun v => ∃ c ∈ S.K, p.pref v c a := by
    have h := (voters V).law.compl fun v => ∃ c ∈ S.K, p.pref v c a
    have he : (voters V).law (fun v => ¬∃ c ∈ S.K, p.pref v c a) =
        (voters V).law (p.Objects S.K a) := Law.eq _ fun v => by simp [Profile.Objects]
    linarith [S.object a ha]
  have hK : S.K.Nonempty := by
    obtain ⟨_,c,hc,_⟩ := (voters V).law.exists_of_pos (one_half_pos.trans_le h1)
    exact ⟨c,hc⟩
  have hc : (0:ℝ) < S.K.card := by exact_mod_cast hK.card_pos
  have hm : (S.K.card:ℝ) ≤ M := by exact_mod_cast S.small
  have hM : (0:ℝ) < M := hc.trans_le hm
  obtain ⟨c,hc',hs⟩ : ∃ c ∈ S.K, 1/(2*(M:ℝ)) ≤ p.share c a := by
    apply Finset.exists_le_of_sum_le hK
    refine le_trans ?_ (h1.trans ((voters V).law.exists_le_sum S.K fun c v => p.pref v c a))
    rw [Finset.sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨c,hc',(x.path (by positivity) hs).2.trans
    (mul_le_mul_of_nonneg_right ?_ (x.nn a))⟩
  rw [div_div_eq_mul_div,div_one]
  linarith

variable [Fintype C]

/-- All costs are bounded by a constant that depends only on `T` and `M`. -/
theorem lots_bound {D e ηM r : ℝ} {d : ℕ} (S : Slate p I T M ε ((1+e)*D) ((1-ηM)*D))
    (hε : ε ≤ 1/2) (hD : 0 ≤ D) (he : e ≤ 1) (hη : 0 ≤ ηM)
    (hr : r ∈ I) (x : Scene p (Space r d)) {a : C} (u : Trail S.s a) (i : Fin (T+2)) :
    (S.lots i).E x.cost ≤ (2+4*M)*4^T*(D*x.cost a) := by
  have ha := x.nn a
  have hp (t : Fin (T+1)) : x.cost (u.c t).val ≤ 4^T*x.cost a :=
    (x.trail_cost u t).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp t.isLt)) ha)
  have hz : 0 ≤ 4^T*(D*x.cost a) := by positivity
  have hM : 0 ≤ (M:ℝ)*(4^T*(D*x.cost a)) := by positivity
  cases i using Fin.lastCases with
  | last =>
    obtain ⟨c,hc,hc'⟩ := S.friend hε x (u.c (Fin.last T)).property
    have h1 : S.Q.E (x.restrict S.K).cost ≤ (1-ηM)*D*x.cost c :=
      S.gain r hr d (x.restrict S.K) ⟨c,hc⟩
    have h2 : (1-ηM)*D*x.cost c ≤ D*(4*M*(4^T*x.cost a)) := by
      refine mul_le_mul (mul_le_of_le_one_left hD (by linarith)) (hc'.trans ?_) (x.nn c) hD
      exact mul_le_mul_of_nonneg_left (hp _) (by positivity)
    rw [S.lots_last]
    change S.Q.E (x.restrict S.K).cost ≤ _
    linarith
  | cast t =>
    have h1 : (S.P t).E (x.restrict (S.s.J t)).cost ≤ (1+e)*D*x.cost (u.c t).val :=
      S.metric t _ (x.restrict (S.s.J t)) (u.c t)
    have h2 : (1+e)*D*x.cost (u.c t).val ≤ 2*D*(4^T*x.cost a) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hD) (hp t) (x.nn _) (by positivity)
    rw [S.lots_metric]
    change (S.P t).E (x.restrict (S.s.J t)).cost ≤ _
    linarith

end Slate

/-- One election in the family of Section 3.6: a profile, the choices of the rule, a
realization in `ℓ_r^d`, a comparator `a = a_0` of positive cost, and a trail
`a_0,a_1,…,a_T`. The metric lotteries guarantee `(1+e)D`. -/
structure Member (α β δ ηM : ℝ) (T M : ℕ) where
  V : Type
  C : Type
  [vf : Fintype V]
  [vn : Nonempty V]
  [cf : Fintype C]
  p : Profile V C
  D : ℝ
  low : 2 + δ ≤ D
  high : D ≤ 3
  e : ℝ
  eps : 0 ≤ e ∧ e ≤ 1
  S : Slate p (Icc α β) T M (δ/30) ((1+e)*D) ((1-ηM)*D)
  r : ℝ
  mem : r ∈ Icc α β
  d : ℕ
  x : Scene p (Space r d)
  a : C
  pos : 0 < x.cost a
  trail : Trail S.s a

attribute [instance] Member.vf Member.vn Member.cf

namespace Member
variable {α β δ ηM : ℝ} {T M : ℕ} (v : Member α β δ ηM T M)

/-- The vector of costs, equation (vector). -/
def vector (i : Fin (T+2)) : ℝ := (v.S.lots i).E v.x.cost / (v.D*v.x.cost v.a) - 1

/-- `SC(a_t)/SC(a_0)`. -/
def mass (t : Fin (T+1)) : ℝ := v.x.cost (v.trail.c t).val / v.x.cost v.a

theorem Dpos (hδ : 0 < δ) : 0 < v.D := by linarith [v.low]

theorem bounded (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 ≤ ηM) :
    v.vector ∈ Icc (fun _ => -1) (fun _ => (2+4*(M:ℝ))*4^T) := by
  have hp := mul_pos (v.Dpos hδ) v.pos
  refine ⟨fun i => ?_,fun i => ?_⟩
  · have h : 0 ≤ (v.S.lots i).E v.x.cost / (v.D*v.x.cost v.a) :=
      div_nonneg (Lot.ge _ v.x.nn) hp.le
    change -1 ≤ _ - 1
    linarith
  · have h := (div_le_iff₀ hp).mpr (v.S.lots_bound (by linarith) (v.Dpos hδ).le v.eps.2
      hη v.mem v.x v.trail i)
    change _ - 1 ≤ _
    linarith

theorem rule_cost (w : Lot (Fin (T+2))) :
    ∑ i, w.w i * v.vector i = (v.S.rule w).E v.x.cost / (v.D*v.x.cost v.a) - 1 := by
  simp only [vector,mul_sub,mul_one,Finset.sum_sub_distrib,w.total,Slate.rule,Lot.blend_E,
    Finset.sum_div,mul_div_assoc]

/-- Round `t` as an election on the survivors `J_t`. -/
def election (t : Fin (T+1)) : Election where
  V := v.V
  C := v.S.s.J t
  p := v.p.restrict (v.S.s.J t)
  s := v.r
  d := v.d
  x := v.x.restrict (v.S.s.J t)
  P := v.S.P t
  D := (1+v.e)*v.D
  metric := v.S.metric t

theorem mass_start : v.mass 0 = 1 := by
  rw [mass,v.trail.start]
  exact div_self v.pos.ne'

/-- The entry of `P^(t)`, multiplied by `D`. -/
theorem entry (hδ : 0 < δ) (t : Fin (T+1)) : (v.vector t.castSucc + 1)*v.D =
    (v.S.P t).E (v.x.restrict (v.S.s.J t)).cost / v.x.cost v.a := by
  rw [vector,sub_add_cancel,v.S.lots_metric]
  change (v.S.P t).E (v.x.restrict (v.S.s.J t)).cost / _ * _ = _
  have := v.Dpos hδ
  have := v.pos
  field_simp

section limits
variable {f : ℕ → Member α β δ ηM T M} {y : Fin (T+2) → ℝ} {L : ℝ}

/-- The elections of round `t` along a sequence, with the comparators `a_t`. -/
abbrev elections (f : ℕ → Member α β δ ηM T M) (t : Fin (T+1)) : ℕ → Election :=
  fun k => (f k).election t
abbrev comparators (f : ℕ → Member α β δ ηM T M) (t : Fin (T+1)) :
    Election.Comparators (elections f t) := fun k => (f k).trail.c t

/-- If `SC(a_t) → 1`, then the entry of `P^(t)` has a nonpositive limit. -/
theorem entry_nonpos (hδ : 0 < δ) (he : Tendsto (fun k => (f k).e) atTop (𝓝 0))
    {t : Fin (T+1)} (hy : Tendsto (fun k => (f k).vector t.castSucc) atTop (𝓝 (y t.castSucc)))
    (hm : Tendsto (fun k => (f k).mass t) atTop (𝓝 1)) : y t.castSucc ≤ 0 := by
  have h := le_of_tendsto_of_tendsto' (hy.add_const 1) ((he.const_add 1).mul hm) fun k => by
    refine le_of_mul_le_mul_right ?_ ((f k).Dpos hδ)
    rw [(f k).entry hδ,mass,mul_right_comm,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((f k).S.metric t _ ((f k).x.restrict _) ((f k).trail.c t))
      (f k).pos.le
  linarith

/-- If also that limit is zero, then `P^(t)` is tight against `a_t`. -/
theorem tight (hδ : 0 < δ) (he : Tendsto (fun k => (f k).e) atTop (𝓝 0))
    (hD : Tendsto (fun k => (f k).D) atTop (𝓝 (1+2*L)))
    {t : Fin (T+1)} (hy : Tendsto (fun k => (f k).vector t.castSucc) atTop (𝓝 0))
    (hm : Tendsto (fun k => (f k).mass t) atTop (𝓝 1)) :
    Election.Tight (elections f t) (comparators f t) L := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hm.eventually_const_lt zero_lt_one] with k hk
    exact (div_pos_iff_of_pos_right (f k).pos).mp hk
  · have h := (he.const_add 1).mul hD
    rw [add_zero,one_mul] at h
    exact h
  · have h := ((hy.add_const 1).mul hD).div hm one_ne_zero
    rw [zero_add,one_mul,div_one] at h
    refine h.congr fun k => ?_
    change ((f k).vector t.castSucc + 1)*(f k).D / (f k).mass t = _
    rw [(f k).entry hδ,mass,div_div_div_cancel_right₀ (f k).pos.ne']
    rfl

/-- Lemma 3 along the sequence: tightness in one round gives `SC(a_{t+1}) → 1`. -/
theorem mass_next (hα : 1 < α) (hL : 1/2 < L) (hL' : L ≤ 1) {t : Fin T}
    (h : Election.Tight (elections f t.castSucc) (comparators f t.castSucc) L)
    (hm : Tendsto (fun k => (f k).mass t.castSucc) atTop (𝓝 1)) :
    Tendsto (fun k => (f k).mass t.succ) atTop (𝓝 1) := by
  choose b hb h1 h2 using fun k => (f k).trail.step t
  have lift {k : ℕ} {q : ℝ} {a b : (f k).S.s.J t.castSucc} (h : Step ((f k).p.arc q) a.val b.val) :
      Step (((f k).p.restrict ((f k).S.s.J t.castSucc)).arc q) a b :=
    h.imp Subtype.ext fun h => ⟨fun e => h.1 (congrArg _ e),h.2⟩
  let b' : Election.Comparators (elections f t.castSucc) := fun k => ⟨b k,hb k⟩
  let c' : Election.Comparators (elections f t.castSucc) := fun k =>
    ⟨((f k).trail.c t.succ).val,(f k).S.s.sub t ((f k).trail.c t.succ).property⟩
  have hf := (h.move (r := threshold (t+1)) (b := b') (c := c') hα (fun k => (f k).mem) hL hL'
    (Election.round_threshold t fun k => (f k).S.s.balanced t.castSucc)
    (fun k => lift (h1 k)) (fun k => lift (h2 k))).2
  have hh := hf.mul hm
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [h.cost] with k hk
  exact div_mul_div_cancel₀ (show (f k).x.cost ((f k).trail.c t.castSucc).val ≠ 0 from hk.ne')

/-- If all metric lotteries are tight, then the last entry has a negative limit. -/
theorem last_neg (hα : 1 < α) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < ηM)
    (hT : 1/3 - δ/48 ≤ threshold T) (hL : 2 + δ ≤ 1+2*L) (hL' : L ≤ 1)
    (h : Election.Tight (elections f (Fin.last T)) (comparators f (Fin.last T)) L)
    (hm : Tendsto (fun k => (f k).mass (Fin.last T)) atTop (𝓝 1))
    (hy : Tendsto (fun k => (f k).vector (Fin.last (T+1))) atTop (𝓝 (y (Fin.last (T+1))))) :
    y (Fin.last (T+1)) < 0 := by
  classical
  obtain ⟨c,hc,hr⟩ := h.committee hα (fun k => (f k).mem) hδ hδ' hL hL' hT
    (fun k => (f k).S.s.balanced (Fin.last T))
    (fun k => (f k).S.K.subtype fun c => c ∈ (f k).S.s.J (Fin.last T)) fun k => by
      refine le_trans (le_of_eq (Law.eq _ fun v => ?_))
        ((f k).S.object _ ((f k).trail.c (Fin.last T)).property)
      constructor
      · intro ho c hc
        exact ho ⟨c,(f k).S.sub hc⟩ (Finset.mem_subtype.mpr hc)
      · exact fun ho c hc => ho c.val (Finset.mem_subtype.mp hc)
  have hf := (h.cost_change hr).mul hm
  rw [mul_one] at hf
  have hu := le_of_tendsto_of_tendsto (hy.add_const 1) (hf.const_mul (1-ηM)) (by
    filter_upwards [h.cost] with k hk
    have hk' : (f k).x.cost ((f k).trail.c (Fin.last T)).val ≠ 0 := hk.ne'
    have hD := (f k).Dpos hδ
    have hg : (f k).S.Q.E ((f k).x.restrict (f k).S.K).cost ≤
        (1-ηM)*(f k).D*(f k).x.cost (c k).val :=
      (f k).S.gain _ (f k).mem _ ((f k).x.restrict (f k).S.K)
        ⟨(c k).val,Finset.mem_subtype.mp (hc k)⟩
    have he : Election.factor (elections f (Fin.last T)) (comparators f (Fin.last T)) c k *
        (f k).mass (Fin.last T) = (f k).x.cost (c k).val / (f k).x.cost (f k).a :=
      div_mul_div_cancel₀ hk'
    change (f k).vector (Fin.last (T+1)) + 1 ≤ (1-ηM)*(_ * _)
    rw [he,vector,sub_add_cancel,(f k).S.lots_last,div_le_iff₀ (mul_pos hD (f k).pos)]
    refine hg.trans_eq ?_
    have := (f k).pos
    field_simp)
  linarith

/-- The sign property: the first nonzero entry of every limit vector is negative. -/
theorem sign (hα : 1 < α) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < ηM)
    (hT : 1/3 - δ/48 ≤ threshold T) (f : ℕ → Member α β δ ηM T M) (y : Fin (T+2) → ℝ)
    (he : Tendsto (Member.e ∘ f) atTop (𝓝 0)) (hy : Tendsto (vector ∘ f) atTop (𝓝 y)) :
    ∃ i, y i < 0 ∧ ∀ j, j < i → y j = 0 := by
  obtain ⟨D,hD,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
    (x := fun k => (f k).D) (fun k => ⟨(f k).low,(f k).high⟩)
  replace he : Tendsto (fun k => (f (φ k)).e) atTop (𝓝 0) := he.comp hφ.tendsto_atTop
  replace hy (i) : Tendsto (fun k => (f (φ k)).vector i) atTop (𝓝 (y i)) :=
    (tendsto_pi_nhds.mp hy i).comp hφ.tendsto_atTop
  obtain ⟨L,rfl⟩ : ∃ L, D = 1+2*L := ⟨(D-1)/2,by ring⟩
  have hL : 1/2 < L := by linarith [hD.1]
  have hL' : L ≤ 1 := by linarith [hD.2]
  have tight' {t : Fin (T+1)} (h0 : y t.castSucc = 0)
      (hm : Tendsto (fun k => (f (φ k)).mass t) atTop (𝓝 1)) :
      Election.Tight (elections (f ∘ φ) t) (comparators (f ∘ φ) t) L :=
    tight (f := f ∘ φ) hδ he ht (h0 ▸ hy t.castSucc) hm
  have masses (t : Fin (T+1)) (h0 : ∀ j, j < t.castSucc → y j = 0) :
      Tendsto (fun k => (f (φ k)).mass t) atTop (𝓝 1) := by
    induction t using Fin.induction with
    | zero => simp only [mass_start]; exact tendsto_const_nhds
    | succ t ih =>
      have hlt : t.castSucc.castSucc < t.succ.castSucc :=
        Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ
      have hm := ih fun j hj => h0 j (hj.trans hlt)
      exact mass_next (f := f ∘ φ) hα hL hL' (tight' (h0 _ hlt) hm) hm
  have last (h0 : ∀ j, j < Fin.last (T+1) → y j = 0) : y (Fin.last (T+1)) < 0 := by
    have hm := masses (Fin.last T) fun j hj => h0 j (hj.trans (Fin.castSucc_lt_last _))
    exact last_neg (f := f ∘ φ) hα hδ hδ' hη hT hD.1 hL'
      (tight' (h0 _ (Fin.castSucc_lt_last _)) hm) hm (hy _)
  have hn : ∃ i, y i ≠ 0 := by
    by_contra! h0
    exact (last fun j _ => h0 j).ne (h0 _)
  obtain ⟨i,hi,hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin (T+2))) {i | y i ≠ 0} hn
  have h0 (j) (hj : j < i) : y j = 0 := by_contra fun h => hmin j h hj
  refine ⟨i,?_,h0⟩
  cases i using Fin.lastCases with
  | last => exact last h0
  | cast t => exact lt_of_le_of_ne (entry_nonpos (f := f ∘ φ) hδ he (hy _) (masses t h0)) hi

end limits
end Member

/-- One mixture for all elections. The number `η` and the positive weights
`w_0,…,w_{T+1}` with sum one precede the profile, the number `D ∈ [2+δ,3]`, the sets of
survivors, the committee and the lotteries. For all these choices, the mixture guarantees
`(1-η)D` in `ℓ_s` for every `s ∈ [α,β]`. -/
theorem one_mixture {α β δ ηM : ℝ} {T : ℕ} (M : ℕ) (hα : 1 < α) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hT : 1/3 - δ/48 ≤ threshold T) (hη : 0 < ηM) (hη' : ηM < 1) :
    ∃ (η : ℝ) (w : Lot (Fin (T+2))), 0 < η ∧ η ≤ ηM ∧ (∀ i, 0 < w.w i) ∧
      ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] (p : Profile V C) (D : ℝ),
        2 + δ ≤ D → D ≤ 3 →
        ∀ S : Slate p (Icc α β) T M (δ/30) ((1+η)*D) ((1-ηM)*D),
          Across (Icc α β) ((1-η)*D) p (S.rule w) := by
  obtain ⟨w,hw,b,hb,h⟩ := Slices.uniform_weights (R := Member α β δ ηM T M) (ε := Member.e)
    (X := Member.vector) (fun v => v.eps.1) (fun v => v.bounded hδ hδ' hη.le)
    (Member.sign hα hδ hδ' hη hT)
  let η := min (b/2) ηM
  have h0 : 0 < η := lt_min (by positivity) hη
  have h1 : η ≤ ηM := min_le_right _ _
  have h2 : η < b := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨η,w,h0,h1,hw,?_⟩
  intro V C _ _ _ p D hD hD' S r hr d x a
  obtain ⟨u⟩ := exists_trail S.s a
  have hDp : 0 < D := by linarith
  rcases (x.nn a).eq_or_lt with ha|ha
  · rw [← ha,mul_zero,Slate.rule,Lot.blend_E]
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (w.nn i) ?_
    have hi := S.lots_bound (by linarith) hDp.le (by linarith) hη.le hr x u i
    rwa [← ha,mul_zero,mul_zero] at hi
  · let v : Member α β δ ηM T M :=
      ⟨V,C,p,D,hD,hD',η,⟨h0.le,by linarith⟩,S,r,hr,d,x,a,ha,u⟩
    have hv := h v h2
    rw [v.rule_cost] at hv
    have hv' : (S.rule w).E x.cost / (D*x.cost a) ≤ 1-η := by
      change (S.rule w).E x.cost / (D*x.cost a) - 1 ≤ -b at hv
      linarith
    rw [mul_assoc]
    exact (div_le_iff₀ (mul_pos hDp ha)).mp hv'

end Voting
