import Voting.Geometry

/-! Section 5.1 and Appendix C. Every tight sequence of elections has a limiting election.
The statements say how the distances, the vote shares and the ballots along the sequence pass
to the limit. `event A` is the event that the voter belongs to the sets `A k`. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Voting

/-- A sequence of candidates along a subsequence extends to the whole sequence. -/
theorem exists_extension {C : ℕ → Type} {g : ℕ → ℕ} (hg : Function.Injective g) (a : ∀ n, C n)
    (b : ∀ k, C (g k)) : ∃ c : ∀ n, C n, ∀ k, c (g k) = b k := by
  classical
  refine ⟨fun n => if h : ∃ k, g k = n then h.choose_spec ▸ b h.choose else a n,fun k => ?_⟩
  have h : ∃ i, g i = g k := ⟨k,rfl⟩
  have key : ∀ i (hi : g i = g k), (hi ▸ b i : C (g k)) = b k := by
    intro i hi
    obtain rfl := hg hi
    rfl
  simp only [dite_eq_left h]
  exact key _ h.choose_spec

theorem scaled_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r)
    (x y z : E) : ‖r⁻¹ • (x - z) - r⁻¹ • (y - z)‖ = dist x y / r := by
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    ← dist_eq_norm,div_eq_inv_mul]

namespace Run
variable (l : Run)
/-- The event that the voter belongs to the sets `A k`. -/
def event (A : ∀ k, Set (l.V k)) : Set l.Ω :=
  Internal U fun k => {w : Sample (l.p k) | Sample.v w ∈ A k}

theorem measurable_event (A : ∀ k, Set (l.V k)) : MeasurableSet (l.event A) :=
  measurable_internal U _

theorem tendsto_event (A : ∀ k, Set (l.V k)) :
    Tendsto (fun k => (l.t k).W.law fun v => v ∈ A k) U (𝓝 (l.μ.real (l.event A))) :=
  (loeb_internal U (fun k => (l.t k).law) hU
    fun k => {w : Sample (l.p k) | Sample.v w ∈ A k}).congr
      fun k => (l.t k).prob_v fun v => v ∈ A k

theorem event_inter (A B : ∀ k, Set (l.V k)) :
    l.event (fun k => A k ∩ B k) = l.event A ∩ l.event B := 
  (internal_inter (fun k => {w : Sample (l.p k) | Sample.v w ∈ A k})
    fun k => {w : Sample (l.p k) | Sample.v w ∈ B k}).symm

theorem event_compl (A : ∀ k, Set (l.V k)) : l.event (fun k => (A k)ᶜ) = (l.event A)ᶜ :=
  (internal_compl fun k => {w : Sample (l.p k) | Sample.v w ∈ A k}).symm

theorem event_ballot {i j : ∀ k, l.C k} (hi : Ultra.Bdd U fun k => (l.t k).loc (i k))
    (hj : Ultra.Bdd U fun k => (l.t k).loc (j k)) :
    ∀ᵐ ω ∂l.μ, ω ∈ l.event (fun k => {v | (l.p k).pref v (i k) (j k)}) →
      ‖l.voter ω - l.point (fun _ => id) i‖ ≤ ‖l.voter ω - l.point (fun _ => id) j‖ := by
  filter_upwards [l.ae_voter] with ω hb hω
  exact le_of_tendsto_of_tendsto (Ultra.tendsto_dist hb hi) (Ultra.tendsto_dist hb hj)
    (Eventually.mono hω fun k hk => (l.t k).closer hk)
end Run

namespace Election
variable {e : ℕ → Election} {a : Comparators e} {L α β q : ℝ}

/-- The farthest candidate stays away from a tight comparator. Otherwise every lottery would
cost little more than the comparator. -/
theorem Tight.farthest (h : Tight e a L) (hL : 0 < L) :
    ∀ᶠ k in atTop, L * (e k).x.cost (a k) ≤ (e k).reach (a k) := by
  filter_upwards [h.cost,h.tight.eventually_const_lt (by linarith : 1+L < 1+2*L)] with k hc ht
  rw [ratio,lt_div_iff₀ hc] at ht
  have hb (b : (e k).C) : (e k).x.cost b ≤ (e k).x.cost (a k) + (e k).reach (a k) := by
    calc
      _ ≤ (voters (e k).V).E fun v =>
          dist ((e k).x.v v) ((e k).x.z (a k)) + (e k).reach (a k) :=
        (voters _).mono fun v => (dist_triangle _ ((e k).x.z (a k)) _).trans
          (add_le_add_right ((e k).dist_le_reach _ _) _)
      _ = _ := by rw [Lot.add,Lot.const]; rfl
  have := ((e k).P.mono hb).trans_eq ((e k).P.const _)
  linarith

/-- The limiting election of balanced profiles, at the scale at which the largest distance of
a candidate to the comparator is one. -/
theorem Tight.exists_limit (h : Tight e a L) (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β)
    (hL : 1/2 < L) (hb : ∀ k, (e k).p.balanced q) :
    ∃ (U : Ultrafilter ℕ) (l : Limit) (place : Comparators e → l.E)
      (event : (∀ k, Set (e k).V) → Set l.Ω),
      (U : Filter ℕ) ≤ atTop ∧ l.L = L ∧ l.q = q ∧ range place = l.K ∧ place a = 0 ∧
      (∀ b c, Tendsto (fun k => dist ((e k).x.z (b k)) ((e k).x.z (c k)) / (e k).reach (a k)) U
        (𝓝 ‖place b - place c‖)) ∧
      (∀ A, MeasurableSet (event A) ∧
        Tendsto (fun k => (voters (e k).V).law fun v => v ∈ A k) U (𝓝 (l.μ.real (event A)))) ∧
      (∀ A B, event (fun k => A k ∩ B k) = event A ∩ event B) ∧
      (∀ A, event (fun k => (A k)ᶜ) = (event A)ᶜ) ∧
      ∀ b c : Comparators e, ∀ᵐ ω ∂l.μ, ω ∈ event (fun k => {v | (e k).p.pref v (b k) (c k)}) →
        ‖l.v ω - place b‖ ≤ ‖l.v ω - place c‖ := by
  choose j hj using fun k => (e k).reach_eq (a k)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.cost.and (h.bound.eventually_const_lt
    (by linarith : 1 < 1+2*L))).and (h.farthest (by linarith)))
  let g (k : ℕ) := k + N
  have hg : StrictMono g := fun _ _ h => Nat.add_lt_add_right h N
  have hR : Ready (e ∘ g) (fun k => a (g k)) (fun k => j (g k)) L α β q L :=
    { tight := h.subseq hg, above := hα, exponent := fun k => hs _, gain := by linarith
      cost := fun k => (hN _ (Nat.le_add_left _ _)).1.1
      bound := fun k => (hN _ (Nat.le_add_left _ _)).1.2, pos := by linarith
      apart := fun k => by
        have hk := hN (g k) (Nat.le_add_left _ _)
        exact (le_div_iff₀ hk.1.1).mpr (hk.2.trans_eq (hj _).symm)
      balanced := fun k => hb _ }
  refine ⟨Run.U.map g,hR.limit,fun b => hR.place fun k => b (g k),
    fun A => hR.run.event fun k => A (g k),?_,rfl,rfl,?_,hR.place_a,fun b c => ?_,fun A =>
    ⟨hR.run.measurable_event _,?_⟩,fun A B => hR.run.event_inter _ _,
    fun A => hR.run.event_compl _,fun b c => ?_⟩
  · exact (map_mono Run.hU).trans hg.tendsto_atTop
  · ext x
    constructor
    · rintro ⟨b,rfl⟩
      exact hR.place_mem _
    · rintro ⟨b,rfl⟩
      obtain ⟨c,hc⟩ := exists_extension hg.injective a b
      exact ⟨c,congrArg hR.place (funext hc)⟩
  · refine tendsto_map'_iff.mpr ((Ultra.tendsto_dist (hR.bdd _) (hR.bdd _)).congr fun k => ?_)
    have hr : 0 < (e (g k)).reach (a (g k)) := hR.reach_pos k
    exact scaled_dist hr _ _ _
  · exact tendsto_map'_iff.mpr (hR.run.tendsto_event fun k => A (g k))
  · exact hR.run.event_ballot (hR.bdd _) (hR.bdd _)

/-- The limiting election without balance, at the scale at which the mean distance of the voters
to the comparator is one half. The distances `ρ k` of a candidate may be unbounded. Its location
`x` is recorded as `x/(1+‖x‖)`, so `place b` has the direction of the candidate and norm one if
the radius is infinite. Fact 4 is the field `rays` of `RayLimit`. -/
theorem Tight.exists_rays (h : Tight e a L) (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β)
    (hL : 1/2 < L) :
    ∃ (U : Ultrafilter ℕ) (l : RayLimit) (place : Comparators e → l.E)
      (event : (∀ k, Set (e k).V) → Set l.Ω),
      (U : Filter ℕ) ≤ atTop ∧ l.L = L ∧ place a = 0 ∧
      (∀ ω, l.S ω ∈ range place ∧ l.C ω ∈ range place ∧ l.F ω ∈ range place) ∧
      (∀ b, Tendsto (fun k => let ρ := radius e a b k / 2; ρ / (1 + ρ)) U (𝓝 ‖place b‖)) ∧
      (∀ A, MeasurableSet (event A) ∧
        Tendsto (fun k => (voters (e k).V).law fun v => v ∈ A k) U (𝓝 (l.μ.real (event A)))) ∧
      (∀ A B, event (fun k => A k ∩ B k) = event A ∩ event B) ∧
      (∀ A, event (fun k => (A k)ᶜ) = (event A)ᶜ) ∧
      ∀ b c : Comparators e, ‖place b‖ < 1 → ‖place c‖ < 1 →
        ∀ᵐ ω ∂l.μ, ω ∈ event (fun k => {v | (e k).p.pref v (b k) (c k)}) →
          ‖l.v ω - (1 - ‖place b‖)⁻¹ • place b‖ ≤ ‖l.v ω - (1 - ‖place c‖)⁻¹ • place c‖ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.cost.and (h.bound.eventually_const_lt
    (by linarith : 1 < 1+2*L)))
  let g (k : ℕ) := k + N
  have hg : StrictMono g := fun _ _ h => Nat.add_lt_add_right h N
  have hc (k) : 0 < (e (g k)).x.cost (a (g k)) := (hN _ (Nat.le_add_left _ _)).1
  let z (k : ℕ) := (2 * (e (g k)).x.cost (a (g k)))⁻¹
  have hz (k) : 0 < z k := inv_pos.mpr (mul_pos two_pos (hc k))
  let l := (h.subseq hg).run hα (fun k => hs _) (by linarith) hc
    (fun k => (hN _ (Nat.le_add_left _ _)).2) hz (B := 1) fun k => by
      change 2 * z k * (e (g k)).x.cost (a (g k)) ≤ 1
      rw [mul_right_comm]
      exact (mul_inv_cancel₀ (mul_pos two_pos (hc k)).ne').le
  let place (b : Comparators e) : Ultra Run.U l.E :=
    l.point (fun _ => compress) fun k => b (g k)
  have hrad (b : Comparators e) (k) : ‖(l.t k).loc (b (g k))‖ = radius e a b (g k) / 2 := by
    refine ((l.t k).norm_loc _).trans ?_
    change z k * dist _ _ = dist _ _ / _ / 2
    rw [div_div,mul_comm _ (2:ℝ),div_eq_inv_mul]
    rfl
  have hn (b : Comparators e) :
      Tendsto (fun k => 1 - ‖compress ((l.t k).loc (b (g k)))‖) Run.U (𝓝 (1 - ‖place b‖)) :=
    (Ultra.tendsto_norm Ultra.bdd_compress).const_sub 1
  have finite (b : Comparators e) (hb : ‖place b‖ < 1) :
      (Ultra.Bdd Run.U fun k => (l.t k).loc (b (g k))) ∧
      l.point (fun _ => id) (fun k => b (g k)) = (1 - ‖place b‖)⁻¹ • place b := by
    have hi := (hn b).inv₀ (sub_pos.mpr hb).ne'
    have he : (fun k => (l.t k).loc (b (g k))) = fun k =>
        (1 - ‖compress ((l.t k).loc (b (g k)))‖)⁻¹ • compress ((l.t k).loc (b (g k))) := by
      funext k
      rw [norm_compress,sub_sub_cancel,compress,smul_smul,inv_mul_cancel₀ (by
        unfold shrink; positivity),one_smul]
    refine ⟨he ▸ Ultra.Bdd.smul_of hi Ultra.bdd_compress,?_⟩
    change Ultra.mk Run.U (fun k => (l.t k).loc (b (g k))) = _
    rw [he]
    exact Ultra.mk_smul hi Ultra.bdd_compress
  have mem (j : ∀ k, l.C k) : l.point (fun _ => compress) j ∈ range place := by
    obtain ⟨c,hc⟩ := exists_extension hg.injective a j
    exact ⟨c,congrArg (l.point fun _ => compress) (funext hc)⟩
  refine ⟨Run.U.map g,l.rayLimit,place,fun A => l.event fun k => A (g k),
    (map_mono Run.hU).trans hg.tendsto_atTop,rfl,l.point_a fun _ => smul_zero _,
    fun ω => ⟨mem _,mem _,mem _⟩,fun b => ?_,fun A => ⟨l.measurable_event _,
      tendsto_map'_iff.mpr (l.tendsto_event fun k => A (g k))⟩,fun A B => l.event_inter _ _,
    fun A => l.event_compl _,fun b c hb hc => ?_⟩
  · refine tendsto_map'_iff.mpr ((Ultra.tendsto_norm Ultra.bdd_compress).congr fun k => ?_)
    rw [norm_compress,shrink,hrad]
    have : 0 ≤ radius e a b (g k) := div_nonneg dist_nonneg ((e (g k)).x.nn _)
    simp only [Function.comp_apply]
    field_simp
    ring
  · have := l.event_ballot (finite b hb).1 (finite c hc).1
    rw [(finite b hb).2,(finite c hc).2] at this
    exact this

end Election
end Voting
