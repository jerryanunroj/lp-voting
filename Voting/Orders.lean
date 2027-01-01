import Voting.Reporting
import Voting.Hereditary
import Mathlib.Data.Fintype.Pi

/-! Section 2.1. Natural numbers are a representation of the reported
orders. Every finite linear order has such a representation. Restricting
a ballot is unchanged by renumbering its remaining entries. -/
noncomputable section
open Finset
open scoped Classical
namespace Voting

variable {V C : Type}

theorem Profile.linear (p : Profile V C) (i : V) : IsLinearOrder C (p.pref i) where
  refl := p.self i
  trans := fun _ _ _ => p.trans
  antisymm := fun _ _ => p.anti
  total := p.total i

/-- Rank a candidate by counting those strictly ahead of it. -/
theorem Profile.represents [Fintype C] (R : V → C → C → Prop) :
    (∀ i, IsLinearOrder C (R i)) ↔
      ∃ p : Profile V C, p.pref = R ∧ ∀ i a, p.rank i a < Fintype.card C := by
  constructor
  · intro h
    let before (i : V) (a : C) := univ.filter fun b => ¬R i a b
    let r (i : V) (a : C) := (before i a).card
    have sub (i : V) (a b : C) (hab : R i a b) : before i a ⊆ before i b :=
      monotone_filter_right univ fun c _ hac hbc => hac ((h i).trans a b c hab hbc)
    have iff (i : V) (a b : C) : r i a ≤ r i b ↔ R i a b := by
      refine ⟨fun hle => ?_,fun hab => card_le_card (sub i a b hab)⟩
      by_contra hn
      have ht : before i b ⊂ before i a := by
        apply (ssubset_iff_of_subset (sub i b a (((h i).total a b).resolve_left hn))).mpr
        exact ⟨b,mem_filter.mpr ⟨mem_univ _,hn⟩,fun he => (mem_filter.mp he).2 ((h i).refl b)⟩
      exact hle.not_gt (card_lt_card ht)
    let p : Profile V C :=
      ⟨r,fun i a b he => (h i).antisymm a b ((iff i a b).mp he.le) ((iff i b a).mp he.ge)⟩
    refine ⟨p,funext fun i => funext fun a => funext fun b => propext (iff i a b),?_⟩
    intro i a
    have hs : before i a ⊂ univ := by
      refine (ssubset_iff_of_subset (subset_univ _)).mpr ⟨a,mem_univ _,?_⟩
      exact fun he => (mem_filter.mp he).2 ((h i).refl a)
    exact (card_lt_card hs).trans_eq card_univ
  · rintro ⟨p,rfl,_⟩
    exact p.linear

variable [Fintype V] [Nonempty V] {p : Profile V C} {D : ℝ}

/-- The hereditary guarantee needs only the relative order of the
remaining candidates. Voters and candidate labels may be arbitrary. -/
theorem hereditary_iff :
    Hereditary D p ↔ ∀ (B : Type) [Fintype B] [Nonempty B]
      (r : Profile V B) (f : B → C), Function.Injective f →
      (∀ i a b, r.pref i a b ↔ p.pref i (f a) (f b)) → ∃ P, General D r P := by
  constructor
  · intro h B _ _ r f hf hr
    let q : Profile V B := ⟨fun i a => p.rank i (f a),fun i => (p.inj i).comp hf⟩
    have eq : r.pref = q.pref := funext fun i => funext fun a => funext fun b => propext (hr i a b)
    obtain ⟨P,hP⟩ := h B q f hf (fun _ _ => rfl)
    exact ⟨P,fun X _ x a => hP X (x.report eq) a⟩
  · intro h B _ _ r f hf hr
    exact h B r f hf (fun i a b => by simp only [Profile.pref,hr])

omit [Nonempty V] in
/-- Up to the encoding there are finitely many profiles on given finite sets. If each of
them admits a number below `D` with a property that depends only on the reported orders,
then some number below `D` works for all of them. -/
theorem Profile.uniform_below [Fintype C] {B : ℝ → Profile V C → Prop} {D : ℝ}
    (hr : ∀ d (p r : Profile V C), p.pref = r.pref → B d p → B d r)
    (hm : ∀ d e (p : Profile V C), d ≤ e → B d p → B e p)
    (h : ∀ p, ∃ d < D, B d p) : ∃ d < D, ∀ p, B d p := by
  have hb (o : V → C → C → Prop) : ∃ d < D, ∀ p : Profile V C, p.pref = o → B d p := by
    by_cases ho : ∃ p : Profile V C, p.pref = o
    · obtain ⟨p,hp⟩ := ho
      obtain ⟨d,hd,hB⟩ := h p
      exact ⟨d,hd,fun r he => hr d p r (hp.trans he.symm) hB⟩
    · exact ⟨D-1,by linarith,fun p hp => (ho ⟨p,hp⟩).elim⟩
  choose f hf' hB using hb
  obtain ⟨o,_,ho⟩ := exists_max_image (univ : Finset (V → C → C → Prop)) f
    ⟨fun _ _ _ => True,mem_univ _⟩
  exact ⟨f o,hf' o,fun p => hm _ _ p (ho p.pref (mem_univ _)) (hB _ p rfl)⟩

end Voting
