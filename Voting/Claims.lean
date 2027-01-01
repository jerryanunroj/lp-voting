import Voting.ElectionSizes
import Voting.BinaryBudget
import Voting.TopTwo
import Voting.Weighted

/-! Claims in the text of Sections 1, 2 and 8 that are not part of a numbered result. -/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace Voting
variable {V C : Type} [Fintype V] [Fintype C]

/-- Section 2.1. Every profile of rankings has a realization in `ℓ_s` for every
`1 ≤ s < ∞`, with distinct locations and strict distance comparisons. -/
theorem Profile.realized [Nonempty V] (p : Profile V C) {s : ℝ} (hs : 1 ≤ s) :
    ∃ (d : ℕ) (x : Scene p (Space s d)), x.strict := by
  let o : Scene p (Space 2 0) := ⟨fun _ => 0,fun _ => 0,fun _ _ _ _ => le_rfl⟩
  obtain ⟨y,hy,_⟩ := o.strict_limit_lp one_lt_two
  let x := y 0
  let e := Fintype.equivFin (V ⊕ C)
  obtain ⟨u,hu⟩ := embed_two hs fun i => Sum.elim x.v x.z (e.symm i)
  have hd (i j : V ⊕ C) :
      dist (u (e i)) (u (e j)) = dist (Sum.elim x.v x.z i) (Sum.elim x.v x.z j) := by
    rw [hu,e.symm_apply_apply,e.symm_apply_apply]
  have hd' (i : V) (b : C) : dist (u (e (.inl i))) (u (e (.inr b))) = dist (x.v i) (x.z b) :=
    hd _ _
  refine ⟨_,x.transport (fun i => u (e (.inl i))) (fun b => u (e (.inr b))) hd',?_,?_⟩
  · have he : Sum.elim (fun i => u (e (.inl i))) (fun b => u (e (.inr b))) = u ∘ e := by
      funext i; cases i <;> rfl
    change Function.Injective (Sum.elim (fun i => u (e (.inl i))) fun b => u (e (.inr b)))
    rw [he]
    intro i j hij
    apply (hy 0).1
    rw [← dist_eq_zero,← hd,dist_eq_zero]
    exact hij
  · intro i b c hne hbc
    change dist (u _) (u _) < dist (u _) (u _)
    rw [hd',hd']
    exact (hy 0).2 i b c hne hbc

omit [Fintype C] in
/-- Section 3.1. The restrictions of a profile are its restrictions to the nonempty subsets
of the candidates. Other names or numbers for the remaining candidates do not matter. -/
theorem hereditary_iff_subsets [Nonempty V] {p : Profile V C} {D : ℝ} :
    Hereditary D p ↔ ∀ S : Finset C, S.Nonempty → ∃ P : Lot S, General D (p.restrict S) P := by
  refine ⟨fun h S hS => ?_,fun h B _ _ r f hf hr => ?_⟩
  · have := hS.to_subtype
    exact h S (p.restrict S) Subtype.val Subtype.val_injective fun _ _ => rfl
  · let S := Finset.univ.image f
    let e : B ≃ S := Equiv.ofBijective
      (fun b => ⟨f b,Finset.mem_image_of_mem f (Finset.mem_univ b)⟩)
      ⟨fun b c h => hf (congrArg Subtype.val h),fun ⟨c,hc⟩ => by
        obtain ⟨b,-,rfl⟩ := Finset.mem_image.mp hc
        exact ⟨b,rfl⟩⟩
    have he (i : S) : f (e.symm i) = i := congrArg Subtype.val (e.apply_symm_apply i)
    obtain ⟨P,hP⟩ := h S (Finset.univ_nonempty.image f)
    refine ⟨P.push e.symm,fun X _ x a => ?_⟩
    let y : Scene (p.restrict S) X := ⟨x.v,fun i => x.z (e.symm i),fun v i j hij => by
      refine x.comp v _ _ ?_
      change r.rank v _ ≤ r.rank v _
      rw [hr,hr,he,he]
      exact hij⟩
    rw [Lot.push_E]
    refine (hP X y (e a)).trans_eq (congrArg (fun b => D * x.cost b) (e.symm_apply_apply a))

/-- A metric guarantee holds in every metric space, whatever its universe. -/
theorem General.any_universe.{u} [Nonempty V] {p : Profile V C} {P : Lot C} {D : ℝ}
    (h : General D p P) {X : Type u} [MetricSpace X] (v : V → X) (z : C → X)
    (hx : ∀ i b c, p.pref i b c → dist (v i) (z b) ≤ dist (v i) (z c)) (a : C) :
    P.E (fun b => (voters V).E fun i => dist (v i) (z b)) ≤
      D * (voters V).E fun i => dist (v i) (z a) := by
  let q : V ⊕ C → X := Sum.elim v z
  let F (i : V ⊕ C) : V ⊕ C → ℝ := fun k => dist (q i) (q k)
  have hF (i j) : dist (F i) (F j) = dist (q i) (q j) := by
    apply le_antisymm
    · exact (dist_pi_le_iff dist_nonneg).mpr fun k => by
        rw [Real.dist_eq]; exact abs_dist_sub_le _ _ _
    · simpa [F,Real.dist_eq] using dist_le_pi_dist (F i) (F j) j
  have hF' (i : V) (b : C) : dist (F (.inl i)) (F (.inr b)) = dist (v i) (z b) := hF _ _
  let y : Scene p (V ⊕ C → ℝ) := ⟨fun i => F (.inl i),fun b => F (.inr b),
    fun i b c hbc => by rw [hF',hF']; exact hx i b c hbc⟩
  have hc : y.cost = fun b => (voters V).E fun i => dist (v i) (z b) :=
    funext fun b => Lot.congr _ fun i => hF' i b
  have := h _ y a
  rwa [hc] at this

/-- Section 1. For two voters with opposite ballots on two candidates, choosing either
candidate with certainty guarantees nothing below three, even on a line and with strict
comparisons. The same holds in every `ℓ_s^d` with `1 ≤ d`. -/
theorem deterministic_lower : ∃ p : Profile (Fin 2) (Fin 2),
    ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] (a : Fin 2) (D : ℝ),
      Fixed.OK Y D p (Lot.point a) → 3 ≤ D := by
  let p : Profile (Fin 2) (Fin 2) := ⟨fun i b => if b = i then 0 else 1,by decide⟩
  refine ⟨p,fun Y _ _ _ a D h => ?_⟩
  obtain ⟨b,hba⟩ : ∃ b : Fin 2, b ≠ a := exists_ne a
  have hall (i : Fin 2) : i = a ∨ i = b := by omega
  have key (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : 3 - t ≤ D * (1+t) := by
    let x : Scene p ℝ :=
      { v := fun i => if i = a then 1-t else 2
        z := fun c => if c = a then 0 else 2
        comp := fun i c c' hc => by
          rcases hall i with rfl|rfl <;> rcases hall c with rfl|rfl <;>
            rcases hall c' with rfl|rfl <;>
            simp [p,Profile.pref,Real.dist_eq,hba,hba.symm] at hc ⊢
          rw [abs_of_pos (by linarith),abs_of_neg (by linarith)]; linarith }
    have hs (i c c') (hne : c ≠ c') (hc : p.pref i c c') :
        dist (x.v i) (x.z c) < dist (x.v i) (x.z c') := by
      rcases hall i with rfl|rfl <;> rcases hall c with rfl|rfl <;>
        rcases hall c' with rfl|rfl <;>
        simp [p,x,Profile.pref,Real.dist_eq,hba,hba.symm] at hne hc ⊢
      rw [abs_of_pos (by linarith),abs_of_neg (by linarith)]; linarith
    have hc (f : Fin 2 → ℝ) : (voters (Fin 2)).E f = (f a + f b)/2 := by
      have : ∑ i, f i = f a + f b := by
        rw [show (Finset.univ : Finset (Fin 2)) = {a,b} by ext i; simpa using hall i,
          Finset.sum_pair hba.symm]
      simp only [Lot.E,voters,← Finset.mul_sum,this,Fintype.card_fin]
      push_cast; ring
    have ht := Fixed.on_real h x hs b
    rw [Lot.point_E] at ht
    simp only [Scene.cost,hc,x,hba,ite_true,ite_false,Real.dist_eq] at ht
    rw [abs_of_pos (show (0:ℝ) < 1-t-0 by linarith),abs_of_neg (show 1-t-2 < 0 by linarith)] at ht
    norm_num at ht
    linarith
  by_contra! hD
  have h1 := key (1/2) (by norm_num) (by norm_num)
  have h2 := key ((3-D)/8) (by linarith) (by linarith)
  nlinarith

/-- Section 2.3. With two candidates equation (budget) is equivalent to the guarantee. -/
theorem budget_iff [Nonempty V] {p : Profile V C} {P : Lot C} {L : ℝ}
    (hc : Fintype.card C = 2) (hL : 1 ≤ L) :
    General L p P ↔ ∀ b, 2 * (1 - p.firstShare (voters V) b) * P.w b ≤
      (L-1) * p.firstShare (voters V) b := by
  refine ⟨fun h b => ?_,fun h => generalBy_voters.mp (first_budget hL h)⟩
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,hab⟩ := exists_ne b
  have hall (c : C) : c = a ∨ c = b := by
    by_contra! hn
    have := Finset.card_le_univ ({a,b,c} : Finset C)
    rw [Finset.card_eq_three.mpr ⟨a,b,c,hab,hn.1.symm,hn.2.symm,rfl⟩,hc] at this
    omega
  have hs : p.firstShare (voters V) b = p.share b a := Law.eq _ fun v =>
    ⟨fun hv => hv a,fun hv c => by rcases hall c with rfl|rfl; exacts [hv,p.self _ _]⟩
  rw [hs]
  exact ((Two.binary_iff hab hall hL).mp h).1

/-- Section 2.3. With two candidates and any number of voters both optima are two. -/
theorem two_candidates (s : ℝ) : DMetM 2 = 2 ∧ DLpM s 2 = 2 := by
  have hb (n : ℕ) : binary n ≤ 2 := by
    unfold binary; split
    · exact le_rfl
    · have : (0:ℝ) ≤ 2/((n:ℝ)^2+1) := by positivity
      linarith
  have h2 : binary 2 = 2 := by simp [binary]
  constructor
  · refine (met_voter_sup (by norm_num)).unique ⟨?_,fun u hu => ?_⟩
    · rintro _ ⟨n,hn,rfl⟩
      exact (NM.two_labels s hn).2.trans_le (hb n)
    · exact (h2 ▸ (NM.two_labels s (n := 2) (by norm_num)).2).symm.trans_le
        (hu ⟨2,by simp,rfl⟩)
  · refine (lp_voter_sup (by norm_num) s).unique ⟨?_,fun u hu => ?_⟩
    · rintro _ ⟨n,hn,rfl⟩
      exact (NM.two_labels s hn).1.trans_le (hb n)
    · exact (h2 ▸ (NM.two_labels s (n := 2) (by norm_num)).1).symm.trans_le
        (hu ⟨2,by simp,rfl⟩)

/-- The first coordinates of a larger space. -/
theorem Space.pad {s : ℝ} (hs : 1 ≤ s) {h d : ℕ} (hd : h ≤ d) :
    ∃ f : Space s h → Space s d, Isometry f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  refine ⟨fun x => WithLp.toLp (expo s) (Fin.append x.ofLp fun _ => 0),
    Isometry.of_dist_eq fun x y => ?_⟩
  have h0 : 0 < s := by linarith
  rw [Space.dist_eq hs,Space.dist_eq hs,Fin.sum_univ_add]
  simp [Real.zero_rpow h0.ne']

/-- Section 8. For fixed numbers of voters and candidates a finite dimension suffices. -/
theorem finite_dimension {s : ℝ} (hs : 1 ≤ s) {n m d : ℕ}
    (hd : (n+m)*(n+m-1)/2 ≤ d) : bySize s d n m = DLpNM s n m := by
  unfold bySize DLpNM Fixed.weakValue Exact.dl
  congr 1
  ext D
  refine ⟨fun h V C _ _ _ _ p hv hc => ?_,fun h => Fixed.weak_from_lp (T := fun i => i = n) d h⟩
  obtain ⟨P,hP⟩ := h V C p hv hc
  refine ⟨P,fun k x a => ?_⟩
  let e := Fintype.equivFinOfCardEq (show Fintype.card (V ⊕ C) = n+m by simp [hv,hc])
  obtain ⟨u,hu⟩ := embed_same hs fun i => Sum.elim x.v x.z (e.symm i)
  obtain ⟨f,hf⟩ := Space.pad hs hd
  have hd (i : V) (b : C) :
      dist (f (u (e (.inl i)))) (f (u (e (.inr b)))) = dist (x.v i) (x.z b) := by
    rw [hf.dist_eq,hu,e.symm_apply_apply,e.symm_apply_apply]; rfl
  have := hP (x.transport (fun i => f (u (e (.inl i)))) (fun b => f (u (e (.inr b)))) hd) a
  rwa [x.transport_cost] at this

end Voting
