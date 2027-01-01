import Voting.ConstructFirst
import Voting.ConstructLimit
import Voting.SecondBound
import Voting.LoyalVoters
import Voting.Vanishing

/-! Proposition 2. Near equality, for exponents in a compact interval `[α,β]` with
`1 < α`. The interval `[p,p]` gives the statement in the paper, and the general case
is used at the end of Section 6. Part (a) is in `ConstructFirst`. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Voting.Election

variable {e : ℕ → Election} {a : Comparators e} {L α β : ℝ}

/-- The largest distance of a candidate to `a`. -/
def reach (e : Election) (a : e.C) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun b => dist (e.x.z a) (e.x.z b)
theorem dist_le_reach (e : Election) (a b : e.C) : dist (e.x.z a) (e.x.z b) ≤ e.reach a :=
  Finset.le_sup' (fun b => dist (e.x.z a) (e.x.z b)) (Finset.mem_univ b)
theorem reach_eq (e : Election) (a : e.C) : ∃ b, dist (e.x.z a) (e.x.z b) = e.reach a := by
  obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun b => dist (e.x.z a) (e.x.z b)
  exact ⟨b,hb.symm⟩

/-- The conditions under which the limiting election is formed. They hold along a
subsequence. The candidates `j` stay away from `a`, so that the largest radius is at least a
positive multiple of the cost of `a`. -/
structure Ready (e : ℕ → Election) (a j : Comparators e) (L α β q r : ℝ) : Prop where
  tight : Tight e a L
  above : 1 < α
  exponent : ∀ k, (e k).s ∈ Icc α β
  gain : 0 < L
  cost : ∀ k, 0 < (e k).x.cost (a k)
  bound : ∀ k, 1 < (e k).D
  pos : 0 < r
  apart : ∀ k, r ≤ radius e a j k
  balanced : ∀ k, (e k).p.balanced q

namespace Ready
variable {j : Comparators e} {q r : ℝ} (h : Ready e a j L α β q r)
include h

theorem far (k) : r * (e k).x.cost (a k) ≤ dist ((e k).x.z (a k)) ((e k).x.z (j k)) :=
  (le_div_iff₀ (h.cost k)).mp (h.apart k)
theorem reach_ge (k) : r * (e k).x.cost (a k) ≤ (e k).reach (a k) :=
  (h.far k).trans ((e k).dist_le_reach _ _)
theorem reach_pos (k) : 0 < (e k).reach (a k) :=
  (mul_pos h.pos (h.cost k)).trans_le (h.reach_ge k)

/-- The sequence at the scale at which the largest candidate radius is one. -/
def run : Run := h.tight.run h.above h.exponent h.gain h.cost h.bound
  (fun k => inv_pos.mpr (h.reach_pos k)) (B := 2/r) fun k => by
    rw [le_div_iff₀ h.pos,mul_comm 2,mul_assoc,mul_assoc,inv_mul_le_iff₀ (h.reach_pos k)]
    linarith [h.reach_ge k]

theorem norm_loc (k) (b : (e k).C) : ‖(h.run.t k).loc b‖ =
    ((e k).reach (a k))⁻¹ * dist ((e k).x.z (a k)) ((e k).x.z b) := (h.run.t k).norm_loc b
theorem loc_le (k) (b : (e k).C) : ‖(h.run.t k).loc b‖ ≤ 1 := by
  rw [h.norm_loc,inv_mul_le_iff₀ (h.reach_pos k),mul_one]
  exact (e k).dist_le_reach _ _
theorem bdd (b : Comparators e) : Ultra.Bdd Run.U fun k => (h.run.t k).loc (b k) :=
  ⟨1,.of_forall fun k => h.loc_le k (b k)⟩

/-- By balance no candidate is far from `a`, so candidates that stay away from `a` relative
to its cost also stay away at the new scale. -/
theorem le_loc (hq : 0 < q) {k} {b : (e k).C}
    (hb : r * (e k).x.cost (a k) ≤ dist ((e k).x.z (a k)) ((e k).x.z b)) :
    r * q / 2 ≤ ‖(h.run.t k).loc b‖ := by
  have hu : q * (e k).reach (a k) ≤ 2 * (e k).x.cost (a k) := by
    obtain ⟨c,hc⟩ := (e k).reach_eq (a k)
    have hne : c ≠ a k := by
      rintro rfl
      exact (h.reach_pos k).ne' (by rw [← hc,dist_self])
    rw [← hc]
    exact ((e k).x.path hq (h.balanced k _ _ hne)).1
  rw [h.norm_loc,← div_eq_inv_mul,le_div_iff₀ (h.reach_pos k)]
  linarith [mul_le_mul_of_nonneg_left hu h.pos.le]

/-- The limiting election of Section 5.3. -/
def limit : Limit := h.run.limit h.loc_le (fun k => by
  obtain ⟨b,hb⟩ := (e k).reach_eq (a k)
  exact ⟨b,by rw [h.norm_loc,hb,inv_mul_cancel₀ (h.reach_pos k).ne']⟩) q h.balanced

/-- The location of a sequence of candidates in the limiting election. -/
def place (b : Comparators e) : h.limit.E := h.run.place b
theorem place_mem (b : Comparators e) : h.place b ∈ h.limit.K := mem_range_self (f := h.run.place) b
theorem place_a : h.place a = 0 := h.run.point_a fun _ => rfl
theorem place_ne (hq : 0 < q) : h.place j ≠ 0 := fun hh => by
  have ht := Ultra.tendsto_norm (h.bdd j)
  rw [show Ultra.mk Run.U (fun k => (h.run.t k).loc (j k)) = 0 from hh,norm_zero] at ht
  linarith [ge_of_tendsto ht (.of_forall fun k => h.le_loc hq (h.far k)),mul_pos h.pos hq]
end Ready

/-- Proposition 2(b). -/
theorem Tight.second (h : Tight e a L) (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β)
    (hL : 1/2 < L) (hL' : L ≤ 1) {q : ℝ} (hq : 1/4 ≤ q) (hq' : q < 1/3)
    (hb : ∀ k, (e k).p.balanced q) {j : Comparators e} (hj : Apart e a j) :
    limsup (share e a j) atTop < 1 - (1+4*q)/7 := by
  obtain ⟨r,hr,hj⟩ := hj
  have hf (n : ℕ) := (frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (x := 0) fun k => (voters (e k).V).law.nonneg _)
    (sub_lt_self (limsup (share e a j) atTop) (eta_pos n))).and_eventually
      ((h.cost.and (h.bound.eventually_const_lt (by linarith : 1 < 1+2*L))).and hj)
  obtain ⟨φ,hφ,hk⟩ := extraction_forall_of_frequently hf
  have hR : Ready (e ∘ φ) (fun n => a (φ n)) (fun n => j (φ n)) L α β q r :=
    { tight := h.subseq hφ, above := hα, exponent := fun k => hs _, gain := by linarith
      cost := fun k => (hk k).2.1.1, bound := fun k => (hk k).2.1.2, pos := hr
      apart := fun k => (hk k).2.2, balanced := fun k => hb _ }
  have hsec := hR.limit.second hq hq' hL hL' (hR.place_mem _) (hR.place_ne (by linarith))
  refine lt_of_le_of_lt (le_of_forall_pos_le_add fun ε hε => ?_) hsec
  have hle := hR.run.share_le (hR.bdd fun n => j (φ n)) (hR.bdd fun n => a (φ n))
    (c := limsup (share e a j) atTop - ε) (Run.hU ((eta_zero.eventually_lt_const hε).mono
      fun k he => (sub_le_sub_left he.le _).trans ((hk k).1.le.trans ((voters _).law.mono
        fun v hv => ((e (φ k)).p.total v _ _).resolve_left hv))))
  rw [show hR.run.point (fun _ => id) (fun n => a (φ n)) = 0 from hR.place_a] at hle
  simp only [sub_zero] at hle
  exact sub_le_iff_le_add.mp hle

/-- Proposition 2(c). Some choice of committee members has distances to the comparator
that vanish relative to its cost. -/
theorem Tight.committee (h : Tight e a L) (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hD : 2 + δ ≤ 1+2*L) (hL' : L ≤ 1)
    {q : ℝ} (hq : 1/3 - δ/48 ≤ q) (hb : ∀ k, (e k).p.balanced q)
    (K : ∀ k, Finset (e k).C)
    (hK : ∀ k, (voters (e k).V).law ((e k).p.Objects (K k) (a k)) ≤ δ/30) :
    ∃ c : Comparators e, (∀ k, c k ∈ K k) ∧ Tendsto (radius e a c) atTop (𝓝 0) := by
  have hn (k) : (K k).Nonempty := by
    by_contra hne
    linarith [hK k,(voters (e k).V).law.all.symm.trans_le ((voters (e k).V).law.mono
      (B := (e k).p.Objects (K k) (a k)) fun v _ c hc => (hne ⟨c,hc⟩).elim)]
  choose c hc hmin using fun k => (K k).exists_min_image
    (fun b => dist ((e k).x.z (a k)) ((e k).x.z b)) (hn k)
  refine ⟨c,hc,?_⟩
  have h0 (k) : 0 ≤ radius e a c k := div_nonneg dist_nonneg ((e k).x.nn _)
  refine tendsto_order.mpr ⟨fun x hx => .of_forall fun k => hx.trans_le (h0 k),fun r hr => ?_⟩
  by_contra hf
  obtain ⟨φ,hφ,hk⟩ := extraction_of_frequently_atTop ((not_eventually.mp hf).and_eventually
    (h.cost.and (h.bound.eventually_const_lt (by linarith : 1 < 1+2*L))))
  have hR : Ready (e ∘ φ) (fun n => a (φ n)) (fun n => c (φ n)) L α β q r :=
    { tight := h.subseq hφ, above := hα, exponent := fun k => hs _, gain := by linarith
      cost := fun k => (hk k).2.1, bound := fun k => (hk k).2.2, pos := hr
      apart := fun k => not_lt.mp (hk k).1, balanced := fun k => hb _ }
  obtain ⟨A,hA,hloyal,hshare⟩ := hR.limit.loyal hd hd' hD hL' hq
  have hq0 : 0 < q := by linarith
  let N (k : ℕ) : Set (Sample (hR.run.p k)) :=
    {w | ¬ (e (φ k)).p.Objects (K (φ k)) (a (φ k)) (Sample.v w)}
  have hN : 1 - δ/30 ≤ hR.run.μ.real (Internal Run.U N) := by
    refine ge_of_tendsto (loeb_internal Run.U _ Run.hU N) (.of_forall fun k => ?_)
    refine le_of_le_of_eq ?_ ((hR.run.t k).prob_v
      fun v => ¬ (e (φ k)).p.Objects (K (φ k)) (a (φ k)) v).symm
    exact (sub_le_sub_left (hK (φ k)) 1).trans_eq ((voters (e (φ k)).V).law.compl _).symm
  have hpos : ∃ ω ∈ A ∩ Internal Run.U N,
      Ultra.Bdd Run.U fun k => (hR.run.t k).voter (Sample.v (ω k)) := by
    by_contra! hcon
    have hz : hR.run.μ.real (A ∩ Internal Run.U N) = 0 := by
      refine le_antisymm ((real_mono_ae (B := ∅) ?_).trans_eq measureReal_empty) measureReal_nonneg
      filter_upwards [hR.run.ae_voter] with ω hω hmem using (hcon ω hmem hω).elim
    have h1 := measureReal_union_add_inter (μ := hR.run.μ) (s := A)
      (measurable_internal Run.U N)
    have h2 : hR.run.μ.real (A ∪ Internal Run.U N) ≤ 1 := measureReal_le_one
    change _ ≤ hR.run.μ.real A at hshare
    linarith
  obtain ⟨ω,⟨hωA,hωN⟩,hω⟩ := hpos
  have hex (k) : ∃ b : (e (φ k)).C, ω k ∈ N k → b ∈ K (φ k) ∧
      (e (φ k)).p.pref (Sample.v (ω k)) b (a (φ k)) := by
    by_cases hm : ω k ∈ N k
    · have hm' : ¬ (e (φ k)).p.Objects (K (φ k)) (a (φ k)) (Sample.v (ω k)) := hm
      unfold Profile.Objects at hm'
      push Not at hm'
      obtain ⟨b,hb,hp⟩ := hm'
      exact ⟨b,fun _ => ⟨hb,hp⟩⟩
    · exact ⟨a (φ k),fun h => (hm h).elim⟩
  choose b hb using hex
  have hev : ∀ᶠ k in Run.U, ω k ∈ N k := hωN
  have hne : hR.place b ≠ 0 := fun hh => by
    have ht := Ultra.tendsto_norm (hR.bdd b)
    rw [show Ultra.mk Run.U (fun k => (hR.run.t k).loc (b k)) = 0 from hh,norm_zero] at ht
    linarith [ge_of_tendsto ht (hev.mono fun k hk =>
      hR.le_loc hq0 ((hR.far k).trans (hmin _ _ (hb k hk).1))),mul_pos hr hq0]
  have hle : ‖hR.run.voter ω - hR.run.place b‖ ≤ ‖hR.run.voter ω‖ := by
    refine le_of_tendsto_of_tendsto (Ultra.tendsto_dist hω (hR.bdd b)) (Ultra.tendsto_norm hω)
      (hev.mono fun k hk => ?_)
    have := (hR.run.t k).closer (hb k hk).2
    rwa [show (hR.run.t k).loc (a (φ k)) = 0 from (hR.run.t k).loc_a,sub_zero] at this
  exact (hloyal ω hωA _ (hR.place_mem b) hne).not_ge hle

end Voting.Election
