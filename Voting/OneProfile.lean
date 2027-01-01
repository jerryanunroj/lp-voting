import Voting.OneProfileTables

/-! Section 4.3, Proposition 3. If every restriction of a profile has a lottery that
guarantees `D` in general metric spaces, where `D` exceeds the two-candidate benchmark,
then some lottery guarantees less than `D` in `ℓ_s`. The voters have any weights, and the
lottery works for all exponents in a compact interval above one. -/
noncomputable section
open scoped Classical
open Finset Set
namespace Voting
variable {V C : Type} [Fintype V] [Fintype C]

/-- A candidate whom all voters rank below some other candidate can be ignored. -/
theorem AcrossBy.extend {W : Lot V} {I : Set ℝ} {D : ℝ} {p : Profile V C} {i j : C}
    (hij : j ≠ i) (h : ∀ v, p.pref v j i) (hD : 0 ≤ D) {Q : Lot {c // c ≠ i}}
    (hQ : AcrossBy W I D (p.pull Subtype.val Subtype.val_injective) Q) :
    AcrossBy W I D p (Q.push Subtype.val) := by
  intro s hs d x a
  rw [Lot.push_E]
  have hq (b : {c // c ≠ i}) := hQ s hs d (x.pull Subtype.val Subtype.val_injective) b
  by_cases ha : a = i
  · subst ha
    exact (hq ⟨j,hij⟩).trans
      (mul_le_mul_of_nonneg_left (W.mono fun v => x.comp v _ _ (h v)) hD)
  · exact hq ⟨a,ha⟩

/-- What the hard realizations force when some voter ranks `a` last. -/
def SplitsFor (p : Profile V C) (P : Lot C) (a : C) :=
  0 < P.w a ∧ (∃ v, p.fav v a) ∧ ∀ v, p.fav v a ∨ ∀ b, 0 < P.w b → p.pref v b a

omit [Fintype V] in
/-- If each candidate ranked last by some voter splits the ballots, then only two
candidates receive first-place votes. -/
theorem two_favorites_of_split [Nonempty V] [Nontrivial C] {p : Profile V C} {P : Lot C}
    (h : ∀ a, (∃ u, ∀ c, p.pref u c a) → SplitsFor p P a) :
    ∃ a c, a ≠ c ∧ ∀ v, p.fav v a ∨ p.fav v c := by
  obtain ⟨a,ha⟩ := p.exists_last (Classical.arbitrary V)
  obtain ⟨hPa,⟨u,hu⟩,hva⟩ := h a ⟨_,ha⟩
  obtain ⟨c,hc⟩ := p.exists_last u
  have hac : a ≠ c := by
    rintro rfl
    obtain ⟨b,hb⟩ := exists_ne a
    exact hb (p.anti (hc b) (hu b))
  obtain ⟨hPc,-,hvc⟩ := h c ⟨u,hc⟩
  refine ⟨a,c,hac,fun v => ?_⟩
  refine (hva v).imp_right fun h₁ => (hvc v).resolve_right fun h₂ => ?_
  exact hac (p.anti (h₂ a hPa) (h₁ c hPc))

variable {α β D : ℝ} {W : Lot V}

/-- The contradiction in the proof of Proposition 3: a law on hard realizations, together
with the statement for fewer candidates, makes the ballots split. -/
theorem split_of_law [Nontrivial C] (hα : 1 < α) (hW : ∀ v, 0 < W.w v) (hD : 1 < D)
    {p : Profile V C} {P : Lot C} (hP : GeneralBy W D p P)
    (ih : ∀ a : C, ∃ D' : ℝ, D' < D ∧ ∃ Q,
      AcrossBy W (Icc α β) D' (p.pull (Subtype.val : {c // c ≠ a} → C) Subtype.val_injective) Q)
    {Ω : Type} [Fintype Ω] (μ : Lot Ω) (M : Ω → V → C → ℝ)
    (hM : ∀ ω, M ω ∈ closure (lpTables (Icc α β) p)) (hc : ∀ ω, ∃ a, tableCost W (M ω) a = 1)
    (hμ : ∀ c, D ≤ μ.E fun ω => tableCost W (M ω) c)
    {a : C} (hlast : ∃ u, ∀ c, p.pref u c a) : SplitsFor p P a := by
  have _ : Nonempty V := W.nonempty
  have real (ω) := closure_convex hα (hM ω)
  -- the metric lottery costs exactly `D` at every table of positive probability
  have hle (ω) : P.E (tableCost W (M ω)) ≤ D := by
    obtain ⟨X,_,_,_,x,hx⟩ := real ω
    obtain ⟨b,hb⟩ := hc ω
    have he : x.costBy W = tableCost W (M ω) := funext fun c => W.congr fun v => hx v c
    have := hP X x b
    rwa [he,hb,mul_one] at this
  have average (Q : Lot C) : D ≤ μ.E fun ω => Q.E (tableCost W (M ω)) := by
    rw [μ.swap Q fun ω c => tableCost W (M ω) c]
    exact Q.ge hμ
  have exact_of_le (Q : Lot C) (h : ∀ ω, 0 < μ.w ω → Q.E (tableCost W (M ω)) ≤ D) (ω : Ω)
      (hω : 0 < μ.w ω) : Q.E (tableCost W (M ω)) = D := by
    let g (ω : Ω) := if 0 < μ.w ω then D - Q.E (tableCost W (M ω)) else 0
    have hg (ω) : 0 ≤ g ω := by
      unfold g; split_ifs with h'
      exacts [sub_nonneg.mpr (h ω h'),le_rfl]
    have he : μ.E g = D - μ.E fun ω => Q.E (tableCost W (M ω)) := by
      rw [← μ.const D,← Lot.sub]
      exact μ.congr_pos fun ω hω => ite_eq_left hω
    have h0 : μ.E g = 0 := le_antisymm (by linarith [average Q]) (μ.ge hg)
    have := μ.zero_of_E hg h0 hω
    rw [show g ω = D - Q.E (tableCost W (M ω)) from ite_eq_left hω] at this
    linarith
  -- a good pair for the comparator `a`
  obtain ⟨ω,hω,ha,hi,hii⟩ : ∃ ω, 0 < μ.w ω ∧ tableCost W (M ω) a = 1 ∧
      (∀ j, (∀ v, M ω v j = M ω v a) → j = a) ∧ ∃ j, D < tableCost W (M ω) j := by
    by_contra! hn
    obtain ⟨D',hD',Q,hQ⟩ := ih a
    let Q' : Lot C := Q.push Subtype.val
    have hQ' (ω) : Q'.E (tableCost W (M ω)) = Q.E fun b => tableCost W (M ω) b := Q.push_E _ _
    have small (ω) (b : C) (hb : b ≠ a) (h1 : tableCost W (M ω) b = 1) :
        Q'.E (tableCost W (M ω)) < D := by
      have := hQ.closure (hM ω) ⟨b,hb⟩
      rw [h1,mul_one] at this
      rw [hQ']
      exact this.trans_lt hD'
    have only (ω) (hω : 0 < μ.w ω) (h : ¬ ∃ b, b ≠ a ∧ tableCost W (M ω) b = 1) :
        tableCost W (M ω) a = 1 ∧ Q'.E (tableCost W (M ω)) ≤ D := by
      push Not at h
      obtain ⟨b,hb⟩ := hc ω
      have hba : b = a := by_contra fun hne => h b hne hb
      subst hba
      refine ⟨hb,Q'.le (hn ω hω hb fun j hj => ?_)⟩
      by_contra hne
      refine h j hne ?_
      rw [← hb]
      exact W.congr hj
    have hall (ω) (hω : 0 < μ.w ω) : Q'.E (tableCost W (M ω)) ≤ D := by
      by_cases h : ∃ b, b ≠ a ∧ tableCost W (M ω) b = 1
      · obtain ⟨b,hb,h1⟩ := h
        exact (small ω b hb h1).le
      · exact (only ω hω h).2
    have hone : μ.E (fun ω => tableCost W (M ω) a) = μ.E fun _ => 1 := by
      refine μ.congr_pos fun ω hω => (only ω hω ?_).1
      rintro ⟨b,hb,h1⟩
      exact (small ω b hb h1).ne (exact_of_le Q' hall ω hω)
    have := hμ a
    rw [hone,Lot.const] at this
    linarith
  obtain ⟨X,_,_,_,x,hx⟩ := real ω
  have he : x.costBy W = tableCost W (M ω) := funext fun c => W.congr fun v => hx v c
  have hL : 1 + 2*((D-1)/2) = D := by ring
  obtain ⟨u,hu⟩ := hlast
  refine last_step (x := x) (L := (D-1)/2) hW (by linarith) ?_ ?_ ?_ hu ?_ ?_
  · rw [hL]; exact hP.against a
  · rw [he,ha]; exact one_pos
  · rw [hL,he,ha,mul_one]
    exact exact_of_le P (fun ω _ => hle ω) ω hω
  · intro j hj
    refine hi j fun v => ?_
    rw [← hx,← hx,hj]
  · rw [hL,he,ha,mul_one]
    exact hii

/-- The benchmark for two candidates, for unrestricted weights or multiples of `1/n`. -/
def AboveSplit (W : Lot V) (D : ℝ) :=
  2 < D ∨ ∃ n : ℕ, 0 < n ∧ binary n < D ∧ ∀ v, ∃ k : ℕ, W.w v = k / n

theorem AboveSplit.one_lt (h : AboveSplit W D) : 1 < D := by
  rcases h with h|⟨n,hn,h,-⟩
  · linarith
  · exact (binary_one hn).trans_lt h

theorem AboveSplit.split_lt (h : AboveSplit W D) (A : V → Prop) : Weighted.split (W.law A) < D := by
  rcases h with h|⟨n,hn,h,hk⟩
  · exact (Weighted.split_two _).trans_lt h
  · choose k hk using hk
    refine (Weighted.split_grid hn (a := ∑ v, if A v then k v else 0) ?_).trans_lt h
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [Lot.prob,Lot.E,sum_mul,Nat.cast_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : A v
    · rw [bit_of hv,hk]; simp [hv]; field_simp
    · simp [hv]

/-- Proposition 3 when all voters have positive weight, by induction on the number of
candidates. -/
theorem one_profile_pos (hα : 1 < α) (hW : ∀ v, 0 < W.w v) (hD : AboveSplit W D) (n : ℕ) :
    ∀ (C : Type) [Fintype C] [Nonempty C] (p : Profile V C), Fintype.card C = n →
      HereditaryBy W D p → ∃ D' : ℝ, 1 ≤ D' ∧ D' < D ∧ ∃ P, AcrossBy W (Icc α β) D' p P := by
  induction n with
  | zero => intro C _ _ p hC; exact (Fintype.card_ne_zero hC).elim
  | succ n ih =>
    intro C _ _ p hC h
    have hD1 := hD.one_lt
    rcases subsingleton_or_nontrivial C with hs|hs
    · refine ⟨1,le_rfl,hD1,voters C,fun s _ d x a => ?_⟩
      rw [one_mul]
      exact Lot.le _ fun b => by rw [Subsingleton.elim b a]
    have ih' (i : C) : ∃ D' : ℝ, 1 ≤ D' ∧ D' < D ∧ ∃ Q, AcrossBy W (Icc α β) D'
        (p.pull (Subtype.val : {c // c ≠ i} → C) Subtype.val_injective) Q := by
      obtain ⟨j,hj⟩ := exists_ne i
      have : Nonempty {c // c ≠ i} := ⟨⟨j,hj⟩⟩
      refine ih _ _ ?_ (h.pull _ _)
      rw [Fintype.card_subtype_compl,hC,Fintype.card_unique,Nat.add_sub_cancel]
    by_cases hd : ∃ i j, j ≠ i ∧ ∀ v, p.pref v j i
    · obtain ⟨i,j,hij,hv⟩ := hd
      obtain ⟨D',h1,hD',Q,hQ⟩ := ih' i
      exact ⟨D',h1,hD',_,hQ.extend hij hv (zero_le_one.trans h1)⟩
    have _ : Nonempty V := W.nonempty
    have hp : Contested p := by
      intro i j
      by_cases hij : i = j
      · exact ⟨Classical.arbitrary V,hij ▸ p.self _ _⟩
      · push Not at hd
        obtain ⟨v,hv⟩ := hd i j (Ne.symm hij)
        exact ⟨v,(p.total _ _ _).resolve_right hv⟩
    by_contra! hno
    have hno' (D' : ℝ) (hD' : D' < D) (P : Lot C) : ¬ AcrossBy W (Icc α β) D' p P := fun hP =>
      hno (max D' 1) (le_max_right _ _) (max_lt hD' hD1) P (hP.mono (le_max_left _ _))
    have hS : IsCompact (⋃ a, tableCost W '' hardTables (Icc α β) W p a) :=
      isCompact_iUnion fun a => (isCompact_hardTables hα hW hp a).image
        (continuous_pi fun c => continuous_tableCost W c)
    rcases lottery_or_law hS D with ⟨D',hD',P,hP⟩|⟨Ω,_,μ,y,hy,hμ⟩
    · exact hno' D' hD' P (across_of_hardTables hW hp fun a M hM =>
        hP _ (mem_iUnion.mpr ⟨a,M,hM,rfl⟩))
    · choose a M hM he using fun ω => mem_iUnion.mp (hy ω)
      obtain ⟨P,hP⟩ := h.self
      obtain ⟨a,c,hac,hf⟩ := two_favorites_of_split (p := p) (P := P) fun b hb =>
        split_of_law hα hW hD1 hP (fun a => (ih' a).imp fun _ h => h.2) μ M (fun ω => (hM ω).1)
          (fun ω => ⟨a ω,(hM ω).2⟩) (by simpa only [he] using hμ) hb
      obtain ⟨Q,hQ⟩ := two_favoritesBy (W := W) (p := p) hac fun v _ => hf v
      exact hno' _ (hD.split_lt _) Q (hQ.across _)

/-- Proposition 3 for the ballots of positive weight. The voters of weight zero have no
location, so this is the stronger form. -/
theorem one_profile_active (hα : 1 < α) [Nonempty C] (W : Lot V) (p : Profile V C)
    (h : HereditaryBy W D p) (hD : AboveSplit W D) :
    ∃ D' : ℝ, 1 ≤ D' ∧ D' < D ∧ ∃ P, AcrossBy W.onActive (Icc α β) D' (p.active W) P := by
  refine one_profile_pos hα (fun v => v.property) ?_ _ C _ rfl h.active
  exact hD.imp_right fun ⟨n,hn,hb,hk⟩ => ⟨n,hn,hb,fun v => hk v⟩

/-- Proposition 3. -/
theorem one_profile {α β : ℝ} (hα : 1 < α) {V C : Type} [Fintype V] [Fintype C] [Nonempty C]
    (W : Lot V) (p : Profile V C) {D : ℝ} (h : HereditaryBy W D p)
    (hD : 2 < D ∨ ∃ n : ℕ, 0 < n ∧ binary n < D ∧ ∀ v, ∃ k : ℕ, W.w v = k / n) :
    ∃ D' : ℝ, D' < D ∧ ∃ P, AcrossBy W (Icc α β) D' p P := by
  obtain ⟨D',-,hD',P,hP⟩ := one_profile_active (β := β) hα W p h hD
  exact ⟨D',hD',P,hP.of_active⟩

end Voting
