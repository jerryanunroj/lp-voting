import Voting.Model

/-! The quasi-kernel argument, with paths padded to exactly two steps
by holding the current vertex. Arcs join distinct candidates. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting
variable {V C : Type}

def Step (R : C → C → Prop) (a b : C) := a=b ∨ R a b
def Independent (R : C → C → Prop) (S : Finset C) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬R a b
def Reaches (R : C → C → Prop) (S : Finset C) (a : C) :=
  ∃ b c, c ∈ S ∧ Step R a b ∧ Step R b c

theorem quasi (R : C → C → Prop) (s : Finset C) :
    ∃ I : Finset C, I ⊆ s ∧ Independent R I ∧ ∀ a ∈ s, Reaches R I a := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨v,hv⟩ := hn
      let k := s.filter (fun i => i ≠ v ∧ ¬R i v)
      have hk : k ⊂ s := filter_ssubset.mpr ⟨v,hv,fun h => h.1 rfl⟩
      obtain ⟨I,hI,hind,hre⟩ := ih k hk
      have his : I ⊆ s := hI.trans hk.1
      have outside (a) (ha : a ∈ s) (ho : a ∉ k) : Step R a v :=
        or_iff_not_imp_left.mpr fun h => by_contra fun hh =>
          ho (mem_filter.mpr ⟨ha,h,hh⟩)
      by_cases hx : ∃ d ∈ I, R v d
      · obtain ⟨d,hd,hr⟩ := hx
        refine ⟨I,his,hind,?_⟩
        intro a ha
        by_cases ho : a ∈ k
        · exact hre a ho
        · exact ⟨v,d,hd,outside a ha ho,.inr hr⟩
      · push Not at hx
        refine ⟨insert v I,insert_subset hv his,?_,?_⟩
        · intro a ha b hb hne
          rcases mem_insert.mp ha with ha'|ha' <;> rcases mem_insert.mp hb with hb'|hb'
          · exact False.elim (hne (ha'.trans hb'.symm))
          · rw [ha']
            exact hx _ hb'
          · rw [hb']
            exact (mem_filter.mp (hI ha')).2.2
          · exact hind a ha' b hb' hne
        · intro a ha
          by_cases ho : a ∈ k
          · obtain ⟨b,c,hc,hb,hbc⟩ := hre a ho
            exact ⟨b,c,mem_insert_of_mem hc,hb,hbc⟩
          · exact ⟨v,v,mem_insert_self _ _,outside a ha ho,.inl rfl⟩
    · exact ⟨∅,empty_subset _,fun _ h => False.elim (notMem_empty _ h),
        fun a ha => False.elim (hn ⟨a,ha⟩)⟩

namespace Profile
variable (p : Profile V C) [Fintype V] [Nonempty V]
def arc (r : ℝ) (a b : C) := a ≠ b ∧ 1-r < p.share b a
def restrict (I : Finset C) : Profile V I where
  rank v a := p.rank v a.val
  inj v _ _ h := Subtype.ext (p.inj v h)

theorem restriction_balanced {r : ℝ} {I : Finset C} (hi : Independent (p.arc r) I) :
    (p.restrict I).balanced r := by
  intro a b hn
  have hne : a.val ≠ b.val := fun e => hn (Subtype.ext e)
  have hh : p.share b.val a.val ≤ 1-r :=
    le_of_not_gt fun h => hi a.val a.property b.val b.property hne ⟨hne,h⟩
  rw [p.share_flip hne] at hh
  change r ≤ p.share a.val b.val
  linarith

theorem independent_iff (r : ℝ) (I : Finset C) :
    Independent (p.arc r) I ↔ (p.restrict I).balanced r := by
  refine ⟨p.restriction_balanced,?_⟩
  intro h a ha b hb hn he
  have hl : r ≤ p.share a b :=
    h ⟨a,ha⟩ ⟨b,hb⟩ (fun e => hn (congrArg Subtype.val e))
  have hu := he.2
  rw [p.share_flip hn] at hu
  linarith

theorem choose_set [Fintype C] [Nonempty C] (r : ℝ) :
    ∃ I : Finset C, I.Nonempty ∧ (p.restrict I).balanced r ∧ ∀ a, Reaches (p.arc r) I a := by
  obtain ⟨I,_,hi,hr⟩ := quasi (p.arc r) univ
  obtain ⟨_,c,hc,_⟩ := hr (Classical.arbitrary C) (mem_univ _)
  exact ⟨I,⟨c,hc⟩,p.restriction_balanced hi,fun a => hr a (mem_univ _)⟩

end Profile

namespace Scene
variable {p : Profile V C} {X : Type} [MetricSpace X]
def restrict (x : Scene p X) (I : Finset C) : Scene (p.restrict I) X where
  v := x.v
  z i := x.z i.val
  comp i b c h := x.comp i b.val c.val h

variable [Fintype V] [Nonempty V]
theorem support {a b : C} (x : Scene p X) {A : V → Prop}
    (h : ∀ i, A i → p.pref i b a) :
    (voters V).law A * dist (x.z a) (x.z b) ≤
        2*(voters V).E (fun i => bit (A i)*dist (x.v i) (x.z a)) ∧
    x.cost b - x.cost a ≤ (1-(voters V).law A)*dist (x.z a) (x.z b) := by
  constructor
  · rw [Lot.prob,← Lot.mul',← Lot.mul]
    apply Lot.mono
    intro i
    by_cases hi : A i
    · rw [bit_of hi]
      linarith [x.comp i _ _ (h i hi),dist_triangle (x.z a) (x.v i) (x.z b),
        dist_comm (x.z a) (x.v i)]
    · simp [hi]
  · have hx (i) : dist (x.v i) (x.z b) - dist (x.v i) (x.z a) ≤
        (1-bit (A i))*dist (x.z a) (x.z b) := by
      by_cases hi : A i
      · rw [bit_of hi]; linarith [x.comp i _ _ (h i hi)]
      · rw [bit_not hi]; linarith [dist_triangle (x.v i) (x.z a) (x.z b)]
    have he := (voters V).mono hx
    rw [Lot.sub,Lot.mul',Lot.sub,Lot.const] at he
    exact he


theorem path {a b : C} {r : ℝ} (x : Scene p X) (hr : 0 < r) (hp : r ≤ p.share b a) :
    r * dist (x.z a) (x.z b) ≤ 2 * x.cost a ∧
    x.cost b ≤ (2/r-1) * x.cost a := by
  have hc := (mul_le_mul_of_nonneg_right hp dist_nonneg).trans (x.close a b)
  refine ⟨hc,?_⟩
  have hs : x.cost b - x.cost a ≤ (1-p.share b a) * dist (x.z a) (x.z b) :=
    (x.support (A := fun i => p.pref i b a) (fun _ h => h)).2
  have hu : r ≤ 1 := hp.trans ((voters V).law.le_one _)
  have hh := hs.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) dist_nonneg)
  rw [sub_mul,one_mul,← mul_div_right_comm,le_sub_iff_add_le,le_div_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_right hh hr.le,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)]

theorem step_bound {r : ℝ} (hr : r ≤ 0.5) (x : Scene p X) {a b}
    (h : Step (p.arc r) a b) : x.cost b ≤ 3 * x.cost a := by
  rcases h with rfl|h
  · linarith [x.nn a]
  · have hrank := h.2
    have hh := (x.path (by norm_num : (0:ℝ) < 1/2)
      (show 1/2 ≤ p.share b a by linarith)).2
    norm_num at hh
    exact hh

end Scene
end Voting
