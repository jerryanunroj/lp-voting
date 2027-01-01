import Voting.Biased

/-! Section 4.1. Suffix minima and maximum drops. The price inequalities alone are
equivalent to the metric guarantee, at a fixed comparator and for voters of any weights. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting
namespace Price
variable {V C : Type} [Fintype C] (p : Profile V C) (a : C) (t : C → ℝ)

theorem minimum (v : V) (b : C) :
    ∃ j, p.pref v b j ∧ ∀ i, p.pref v b i → t j ≤ t i := by
  let s := univ.filter (fun i => p.pref v b i)
  have hs : s.Nonempty := ⟨b,by simp [s]⟩
  obtain ⟨j,hj,h⟩ := exists_min_image s t hs
  exact ⟨j,(mem_filter.mp hj).2,fun i hi => h i (by simp [s,hi])⟩

include a in
theorem maximum (v : V) : ∃ d : C × C, p.pref v d.1 d.2 ∧ ∀ i j,
    p.pref v i j → t i - t j ≤ t d.1 - t d.2 := by
  let s := univ.filter (fun x : C × C => p.pref v x.1 x.2)
  have hs : s.Nonempty := ⟨(a,a),by simp [s]⟩
  obtain ⟨d,hd,h⟩ := exists_max_image s (fun x => t x.1 - t x.2) hs
  exact ⟨d,(mem_filter.mp hd).2,fun i j hij => h (i,j) (by simp [s,hij])⟩

def pick (v b) := (minimum p t v b).choose
def pair (v) := (maximum p a t v).choose
def suffix (v b) := t (pick p t v b)
def drop (v) := t (pair p a t v).1 - t (pair p a t v).2

theorem nonneg (v) : 0 ≤ drop p a t v := by
  simpa only [sub_self,drop,pair] using (maximum p a t v).choose_spec.2 a a (p.self v a)

theorem bounds (v b) : suffix p t v b ≤ t b ∧ t b ≤ drop p a t v + suffix p t v b :=
  ⟨(minimum p t v b).choose_spec.2 b (p.self v b),
   sub_le_iff_le_add.mp ((maximum p a t v).choose_spec.2 _ _
      (minimum p t v b).choose_spec.1)⟩

theorem mono (v i j) (h : p.pref v i j) : suffix p t v i ≤ suffix p t v j :=
  (minimum p t v i).choose_spec.2 _ (p.trans h (minimum p t v j).choose_spec.1)

/-- Equation (chains) evaluated at the distances to the comparator. -/
theorem chains {X : Type} [MetricSpace X] {p : Profile V C} (a : C) (x : Scene p X) (v : V) :
    let prices := fun b => dist (x.z a) (x.z b)
    drop p a prices v ≤ 2 * dist (x.v v) (x.z a) ∧
      ∀ b, dist (x.v v) (x.z b) ≤ dist (x.v v) (x.z a) + suffix p prices v b := by
  let t (b : C) := dist (x.z a) (x.z b)
  constructor
  · let i := (pair p a t v).1
    let j := (pair p a t v).2
    have ho : p.pref v i j := (maximum p a t v).choose_spec.1
    change dist (x.z a) (x.z i) - dist (x.z a) (x.z j) ≤ _
    linarith [dist_triangle (x.z a) (x.v v) (x.z i),dist_comm (x.z a) (x.v v),
      x.comp _ _ _ ho,dist_triangle (x.v v) (x.z a) (x.z j)]
  · intro b
    exact (x.comp _ _ _ (minimum p t v b).choose_spec.1).trans (dist_triangle _ _ _)

end Price
open Price
variable {V C : Type} [Fintype V] [Fintype C]
    {W : Lot V} {p : Profile V C} {a : C} {L : ℝ} {P : Lot C}

theorem AgainstBy.prices (g : AgainstBy W (1+2*L) p P a) (t : C → ℝ) (ha : t a = 0) :
    W.E (fun v => P.E (suffix p t v)) ≤ L * W.E (drop p a t) :=
  g.signed t _ _ ha (Price.nonneg p a t) (bounds p a t) (Price.mono p t)

theorem Against.prices [Nonempty V] (g : Against (1+2*L) p P a) (t : C → ℝ) (ha : t a = 0) :
    (voters V).E (fun v => P.E (suffix p t v)) ≤ L * (voters V).E (drop p a t) :=
  AgainstBy.prices g t ha

theorem price_criterionBy (hl : 0 ≤ L) :
    AgainstBy W (1+2*L) p P a ↔ ∀ t : C → ℝ, t a = 0 →
      W.E (fun v => P.E (suffix p t v)) ≤ L * W.E (drop p a t) := by
  refine ⟨AgainstBy.prices,?_⟩
  intro h X _ x
  let t (b : C) := dist (x.z a) (x.z b)
  have hh (v b) := (Price.chains a x v).2 b
  have hr (v) := (Price.chains a x v).1
  have he := W.mono (fun v => P.mono (hh v))
  simp only [Lot.add,Lot.const] at he
  rw [Lot.swap] at he
  have hd := W.mono hr
  rw [Lot.mul] at hd
  unfold Scene.costBy
  linarith [h t (dist_self _),mul_le_mul_of_nonneg_left hd hl]

theorem price_criterion [Nonempty V] (hl : 0 ≤ L) :
    Against (1+2*L) p P a ↔ ∀ t : C → ℝ, t a = 0 →
      (voters V).E (fun v => P.E (suffix p t v)) ≤ L * (voters V).E (drop p a t) :=
  price_criterionBy hl

end Voting
