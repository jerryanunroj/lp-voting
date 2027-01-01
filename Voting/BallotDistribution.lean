import Voting.OneProfile

/-! Section 4.3. Ballot distributions. A ballot distribution is a lottery on the rankings
of a finite set of candidates. A realization consists of finitely many weighted voters
whose ballots have this distribution, and voters with the same ballot may have different
locations. It suffices to check one location per ballot, and Proposition 3 is stated in
this form. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting
variable {V B C : Type} [Fintype V] [Fintype B] [Fintype C]

/-- The rankings of the candidates, with place `0` for the favorite. -/
def Ranking (C : Type) [Fintype C] : Type := C ≃ Fin (Fintype.card C)

/-- The place of candidate `c`. -/
def Ranking.place (σ : Ranking C) : C ≃ Fin (Fintype.card C) := σ

instance : Finite (Ranking C) := inferInstanceAs (Finite (C ≃ Fin (Fintype.card C)))
instance : Fintype (Ranking C) := Fintype.ofFinite _

/-- The profile with one voter for each ranking. -/
def ballots (C : Type) [Fintype C] : Profile (Ranking C) C where
  rank σ c := σ.place c
  inj σ := Fin.val_injective.comp σ.place.injective

namespace Profile

omit [Fintype V] in
theorem ballot_place (p : Profile V C) (v : V) (b : C) :
    (univ.filter fun c => p.rank v c < p.rank v b).card < Fintype.card C :=
  card_lt_card (filter_ssubset.mpr ⟨b,mem_univ _,lt_irrefl _⟩)

omit [Fintype V] in
theorem ballot_lt (p : Profile V C) (v : V) {b c : C} (h : p.rank v b < p.rank v c) :
    (univ.filter fun d => p.rank v d < p.rank v b).card <
      (univ.filter fun d => p.rank v d < p.rank v c).card := by
  refine card_lt_card ⟨fun d hd => ?_,fun hs => ?_⟩
  · simp only [mem_filter,mem_univ,true_and] at hd ⊢
    exact hd.trans h
  · have := hs (show b ∈ univ.filter fun d => p.rank v d < p.rank v c by simpa using h)
    simp at this

/-- The ranking of voter `v`. -/
def ballot (p : Profile V C) (v : V) : Ranking C :=
  Equiv.ofBijective (fun b => ⟨_,p.ballot_place v b⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun b c h => by
      have h' := congrArg Fin.val h
      rcases lt_trichotomy (p.rank v b) (p.rank v c) with hl|he|hl
      · exact ((p.ballot_lt v hl).ne h').elim
      · exact p.inj v he
      · exact ((p.ballot_lt v hl).ne' h').elim,by simp⟩)

omit [Fintype V] in
theorem ballot_pref (p : Profile V C) (v : V) (b c : C) :
    (ballots C).pref (p.ballot v) b c ↔ p.pref v b c := by
  constructor
  · intro h
    by_contra hn
    exact (p.ballot_lt v (not_le.mp hn)).not_ge h
  · intro h
    rcases (show p.rank v b ≤ p.rank v c from h).eq_or_lt with he|hl
    · rw [p.inj v he]; exact (ballots C).self _ _
    · exact (p.ballot_lt v hl).le

end Profile

/-- The lottery `P` guarantees `D` in general metric spaces for the ballot distribution `w`. -/
def MetricFor (w : Lot (Ranking C)) (D : ℝ) (P : Lot C) : Prop :=
  ∀ (V : Type) [Fintype V] (W : Lot V) (ballot : V → Ranking C), W.push ballot = w →
    GeneralBy W D ((ballots C).assign ballot) P

/-- The lottery `P` guarantees `D` in `ℓ_s`, for all `s ∈ I`, for the ballot distribution `w`. -/
def LpFor (I : Set ℝ) (w : Lot (Ranking C)) (D : ℝ) (P : Lot C) : Prop :=
  ∀ (V : Type) [Fintype V] (W : Lot V) (ballot : V → Ranking C), W.push ballot = w →
    AcrossBy W I D ((ballots C).assign ballot) P

theorem Lot.push_active (W : Lot V) : W.onActive.push (Subtype.val : W.Active → V) = W := by
  apply Lot.eq_of_weights
  funext v
  change W.onActive.E (fun u => bit (u.val = v)) = _
  rw [W.onActive_E fun u => bit (u = v)]
  simp [Lot.E,bit]

variable {w : Lot (Ranking C)} {D : ℝ} {P : Lot C} {I : Set ℝ}

/-- One location for each ballot of positive weight suffices, in general metric spaces. -/
theorem metricFor_iff : MetricFor w D P ↔ GeneralBy w.onActive D ((ballots C).active w) P := by
  refine ⟨fun h => h w.Active w.onActive Subtype.val w.push_active,?_⟩
  rintro h V _ W g rfl X _ x a
  obtain ⟨y,-,hy⟩ := x.exists_worst W g (q := ballots C) (fun _ _ _ h => h) P D a
  linarith [h X y a]

/-- One location for each ballot of positive weight suffices, in `ℓ_s`. -/
theorem lpFor_iff : LpFor I w D P ↔ AcrossBy w.onActive I D ((ballots C).active w) P := by
  refine ⟨fun h => h w.Active w.onActive Subtype.val w.push_active,?_⟩
  rintro h V _ W g rfl s hs d x a
  obtain ⟨y,-,hy⟩ := x.exists_worst W g (q := ballots C) (fun _ _ _ h => h) P D a
  linarith [h s hs d y a]

/-- For a metric guarantee the ballots of weight zero can be given locations as well. -/
theorem metricFor_iff_all : MetricFor w D P ↔ GeneralBy w D (ballots C) P :=
  metricFor_iff.trans ⟨GeneralBy.of_active,GeneralBy.active⟩

/-- The ballot distribution restricted to the candidates in `S`. -/
def Lot.restrict (w : Lot (Ranking C)) (S : Finset C) : Lot (Ranking S) :=
  w.push ((ballots C).pull (Subtype.val : S → C) Subtype.val_injective).ballot

theorem hereditary_ballots
    (h : ∀ S : Finset C, S.Nonempty → ∃ P : Lot S, MetricFor (w.restrict S) D P) :
    HereditaryBy w D (ballots C) := by
  intro B _ _ r f hf hr
  let S := univ.image f
  let e : B ≃ S := Equiv.ofBijective (fun b => ⟨f b,mem_image_of_mem f (mem_univ b)⟩)
    ⟨fun b c h => hf (congrArg Subtype.val h),fun ⟨c,hc⟩ => by
      obtain ⟨b,-,rfl⟩ := mem_image.mp hc
      exact ⟨b,rfl⟩⟩
  obtain ⟨P,hP⟩ := h S (univ_nonempty.image f)
  refine ⟨P.push e.symm,fun X _ x a => ?_⟩
  let q := (ballots C).pull (Subtype.val : S → C) Subtype.val_injective
  have hq := hP (Ranking C) w q.ballot rfl
  let y : Scene ((ballots S).assign q.ballot) X :=
    ⟨x.v,fun i => x.z (e.symm i),fun σ i j hij => by
      refine x.comp σ _ _ ?_
      have h' : (ballots C).pref σ i j := (q.ballot_pref σ i j).mp hij
      have he (i : S) : f (e.symm i) = i := congrArg Subtype.val (e.apply_symm_apply i)
      change r.rank σ _ ≤ r.rank σ _
      rw [hr,hr,he,he]
      exact h'⟩
  have := hq X y (e a)
  rw [Lot.push_E]
  refine this.trans_eq (congrArg (fun b => D * x.costBy w b) (e.symm_apply_apply a))

/-- Proposition 3 as in the paper. The lottery works for all exponents in `[α,β]`. -/
theorem one_ballot_distribution {α β : ℝ} (hα : 1 < α) [Nonempty C] (w : Lot (Ranking C))
    (h : ∀ S : Finset C, S.Nonempty → ∃ P : Lot S, MetricFor (w.restrict S) D P)
    (hD : 2 < D ∨ ∃ n : ℕ, 0 < n ∧ binary n < D ∧ ∀ σ, ∃ k : ℕ, w.w σ = k / n) :
    ∃ D' : ℝ, D' < D ∧ ∃ P, LpFor (Set.Icc α β) w D' P := by
  obtain ⟨D',-,hD',P,hP⟩ := one_profile_active (β := β) hα w _ (hereditary_ballots h) hD
  exact ⟨D',hD',P,lpFor_iff.mpr hP⟩

section Profiles
variable {W : Lot V} {p : Profile V C}

/-- The ballot distribution of a profile. -/
def ballotLaw [Nonempty V] (p : Profile V C) : Lot (Ranking C) := (voters V).push p.ballot

/-- The weights in the ballot distribution of `n` voters are multiples of `1/n`. -/
theorem ballotLaw_grid [Nonempty V] (p : Profile V C) (σ : Ranking C) :
    ∃ k : ℕ, (ballotLaw p).w σ = k / Fintype.card V := by
  obtain ⟨k,-,hk⟩ := voters_grid fun v => p.ballot v = σ
  exact ⟨k,(eq_div_iff (by positivity)).mpr hk⟩

/-- Copying the locations of the ballots to the voters. -/
theorem Scene.exists_copy {X : Type} [MetricSpace X] (hW : ∀ v, 0 < W.w v) (g : V → Ranking C)
    (hg : ∀ v b c, p.pref v b c → (ballots C).pref (g v) b c)
    (y : Scene ((ballots C).active (W.push g)) X) :
    ∃ x : Scene p X, x.costBy W = y.costBy (W.push g).onActive := by
  have ha (v) : 0 < (W.push g).w (g v) := by
    change 0 < ∑ i, W.w i * bit (g i = g v)
    exact sum_pos' (fun i _ => mul_nonneg (W.nn i) (bit_nn _))
      ⟨v,mem_univ _,by simpa using hW v⟩
  let g' (v : V) : (W.push g).Active := ⟨g v,ha v⟩
  refine ⟨(y.assign g').reorder hg,?_⟩
  have he : W.push g' = (W.push g).onActive := by
    apply Lot.eq_of_weights
    funext σ
    exact W.congr fun v => congrArg bit (propext Subtype.ext_iff)
  funext a
  rw [← he]
  exact y.assign_cost g' a

theorem generalBy_iff (hW : ∀ v, 0 < W.w v) :
    GeneralBy W D p P ↔ MetricFor (W.push p.ballot) D P := by
  constructor
  · intro h
    refine metricFor_iff.mpr fun X _ y a => ?_
    obtain ⟨x,hx⟩ := y.exists_copy hW p.ballot fun v b c => (p.ballot_pref v b c).mpr
    rw [← hx]
    exact h X x a
  · exact fun h => (h V W p.ballot rfl).transport fun v b c => (p.ballot_pref v b c).mp

theorem acrossBy_iff (hW : ∀ v, 0 < W.w v) :
    AcrossBy W I D p P ↔ LpFor I (W.push p.ballot) D P := by
  constructor
  · intro h
    refine lpFor_iff.mpr fun s hs d y a => ?_
    obtain ⟨x,hx⟩ := y.exists_copy hW p.ballot fun v b c => (p.ballot_pref v b c).mpr
    rw [← hx]
    exact h s hs d x a
  · exact fun h => (h V W p.ballot rfl).transport fun v b c => (p.ballot_pref v b c).mp

variable [Nonempty V]

theorem voters_pos (v : V) : 0 < (voters V).w v := by
  change 0 < (Fintype.card V : ℝ)⁻¹
  positivity

/-- A lottery has the same metric guarantee for a profile and for its ballot distribution. -/
theorem general_iff : General D p P ↔ MetricFor (ballotLaw p) D P := generalBy_iff voters_pos

/-- The same equivalence in `ℓ_s`. -/
theorem across_iff : Across I D p P ↔ LpFor I (ballotLaw p) D P := acrossBy_iff voters_pos

end Profiles
end Voting
