import Voting.Construct
import Voting.Election
import Voting.FirstBound

/-! Sections 5.1 and 5.2. A tight sequence of elections in `ℓ_s^d` gives a limiting election
at every scale at which the comparator costs are bounded. The proof of Proposition 2(a)
uses the scale at which the voter distances have mean one half. -/
noncomputable section
open Filter Topology Set
namespace Voting.Election

variable {e : ℕ → Election} {a : Comparators e} {L α β : ℝ}

/-- The labels of Lemma 4 for one election, with the scale `z`. -/
def trial (e : Election) (a : e.C) (hD : 1 < e.D) {z : ℝ} (hz : 0 < z) :
    Trial e.p (Space e.s e.d) :=
  have h : Against (1+2*((e.D-1)/2)) e.p e.P a := by
    rw [show 1+2*((e.D-1)/2) = e.D by ring]; exact e.metric.against a
  { W := voters e.V, x := e.x, a := a, P := e.P, Q := (Choice.exists_good h).choose, L := (e.D-1)/2
    hl := by linarith, flow := (Choice.exists_good h).choose_spec, z := z, hz := hz }

/-- The parameters of the guarantees tend to the parameter of the limit. -/
theorem Tight.rate (h : Tight e a L) : Tendsto (fun k => ((e k).D-1)/2) atTop (𝓝 L) := by
  have := (h.bound.sub_const 1).div_const 2
  rwa [show (1+2*L-1)/2 = L by ring] at this

/-- A tight sequence at a scale at which the comparator costs are bounded. -/
def Tight.run (h : Tight e a L) (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β) (hL : 0 < L)
    (hc : ∀ k, 0 < (e k).x.cost (a k)) (hD : ∀ k, 1 < (e k).D) {z : ℕ → ℝ} (hz : ∀ k, 0 < z k)
    {B : ℝ} (hB : ∀ k, 2 * z k * (e k).x.cost (a k) ≤ B) : Run where
  V k := (e k).V
  C k := (e k).C
  E k := Space (e k).s (e k).d
  p k := (e k).p
  t k := (e k).trial (a k) (hD k) (hz k)
  modulus := lp_modulus hα _ _ hs
  L := L
  rate := h.rate
  slack := by
    let t (k : ℕ) := (e k).trial (a k) (hD k) (hz k)
    have hr : Tendsto (fun k => (t k).L) atTop (𝓝 L) := h.rate
    have hd := (h.bound.sub h.tight).const_mul (B/2)
    rw [sub_self,mul_zero] at hd
    have hx (k) : (t k).slackCost ≤ B/2 * ((e k).D - ratio e a k) := by
      have he : (t k).slackCost =
          z k * (e k).x.cost (a k) * ((e k).D - ratio e a k) := by
        change z k * ((1+2*(((e k).D-1)/2)) * (e k).x.cost (a k) - (e k).P.E (e k).x.cost) = _
        unfold ratio
        field_simp [(hc k).ne']
        ring
      have hn : 0 ≤ (e k).D - ratio e a k :=
        nonneg_of_mul_nonneg_right (he ▸ (t k).slack_nn) (mul_pos (hz k) (hc k))
      rw [he]
      exact mul_le_mul_of_nonneg_right (by linarith [hB k]) hn
    have := ((hr.inv₀ hL.ne').const_add 1).mul (squeeze_zero (fun k => (t k).slack_nn) hx hd)
    simpa only [Trial.σ,one_div,mul_zero] using this
  B := B
  mean := hB

set_option linter.unusedVariables false in
/-- Proposition 2(a). The upper bound on `L` is not needed. -/
theorem Tight.first (h : Tight e a L) (hα : 1 < α) (hs : ∀ k, (e k).s ∈ Icc α β)
    (hL : 1/2 < L) (hL' : L ≤ 1) {j : Comparators e} (hj : Apart e a j) :
    limsup (share e a j) atTop ≤ (1+L)/(1+2*L) := by
  by_contra! hn
  obtain ⟨c,hc,hc'⟩ := exists_between hn
  obtain ⟨r,hr,hj⟩ := hj
  have h0 : 0 < c := lt_trans (by positivity) hc
  have hf := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_le atTop (x := 0) fun k => (voters (e k).V).law.nonneg _) hc'
  obtain ⟨φ,hφ,hk⟩ := extraction_of_frequently_atTop
    (hf.and_eventually ((h.cost.and (h.bound.eventually_const_lt
      (by linarith : 1 < 1+2*L))).and hj))
  let z (k : ℕ) := 1 / (2 * (e (φ k)).x.cost (a (φ k)))
  have hz (k) : 0 < z k := by have := (hk k).2.1.1; positivity
  have hz1 (k) : 2 * z k * (e (φ k)).x.cost (a (φ k)) = 1 := by
    have := (hk k).2.1.1.ne'
    unfold z; field_simp
  let l := (h.subseq hφ).run hα (fun k => hs _) (by linarith) (fun k => (hk k).2.1.1)
    (fun k => (hk k).2.1.2) hz (fun k => (hz1 k).le)
  let J (k : ℕ) : l.C k := j (φ k)
  have hv (k) : c ≤ (e (φ k)).p.share (J k) (a (φ k)) := (hk k).1.le.trans
    ((voters _).law.mono fun v hv => ((e (φ k)).p.total v _ _).resolve_left hv)
  have hrad (k) : ‖(l.t k).loc (J k)‖ = z k * dist ((e (φ k)).x.z (a (φ k)))
      ((e (φ k)).x.z (J k)) := (l.t k).norm_loc _
  have hb : Ultra.Bdd Run.U fun k => (l.t k).loc (J k) := by
    refine ⟨1/c,.of_forall fun k => ?_⟩
    rw [hrad,le_div_iff₀ h0]
    have := mul_le_mul_of_nonneg_left (((e (φ k)).x.path h0 (hv k)).1) (hz k).le
    linarith [hz1 k]
  have hne : l.point (fun _ => id) J ≠ 0 := by
    intro hh
    have ht := Ultra.tendsto_norm hb
    rw [show Ultra.mk Run.U (fun k => (l.t k).loc (J k)) = 0 from hh,norm_zero] at ht
    have := ge_of_tendsto (b := r/2) ht (.of_forall fun k => by
      have h1 := (hk k).2.2
      rw [radius,le_div_iff₀ (hk k).2.1.1] at h1
      rw [hrad]
      have := mul_le_mul_of_nonneg_left h1 (hz k).le
      have e : z k * (r * (e (φ k)).x.cost (a (φ k))) = r/2 := by linear_combination r/2 * hz1 k
      linarith)
    linarith
  have ha : l.point (fun _ => id) (fun k => (l.t k).a) = 0 := l.point_a fun _ => rfl
  have hs := l.share_le (j := fun k => (l.t k).a) hb
    ⟨0,.of_forall fun k => by simp⟩ (.of_forall hv)
  simp only [ha,sub_zero] at hs
  have hfirst := l.rayLimit.first (show 0 < L by linarith) hne
  change L * l.μ.real {ω | ‖l.voter ω - l.point (fun _ => id) J‖ ≤ ‖l.voter ω‖} ≤
    (1+L) * (1 - l.μ.real {ω | ‖l.voter ω - l.point (fun _ => id) J‖ ≤ ‖l.voter ω‖}) at hfirst
  rw [div_lt_iff₀ (by linarith)] at hc
  nlinarith

end Voting.Election
