import Voting.Orders

/-! Section 7.4. For fixed sizes there are finitely many profiles up to the names of the
voters and candidates and the encoding of the ballots. A strict gain on each of them is
therefore a gain by one positive amount. -/
noncomputable section
namespace Voting

/-- A bijection preserves the uniform distribution on the voters. -/
theorem voters_equiv {V W : Type} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] (e : W ≃ V)
    (f : V → ℝ) : (voters W).E (f ∘ e) = (voters V).E f := by
  simp only [Lot.E,voters,Fintype.card_congr e,Function.comp_apply]
  exact Equiv.sum_comp e fun v => (Fintype.card V:ℝ)⁻¹ * f v

variable {V W C : Type} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W]
  {D : ℝ} {p : Profile V C}

/-- The same ballots with other names for the voters. -/
def Profile.rename (p : Profile V C) (e : W ≃ V) : Profile W C :=
  ⟨fun i => p.rank (e i),fun i => p.inj (e i)⟩
def Scene.rename {X : Type} [MetricSpace X] (x : Scene p X) (e : W ≃ V) :
    Scene (p.rename e) X := ⟨fun i => x.v (e i),x.z,fun i => x.comp (e i)⟩
theorem Scene.rename_cost {X : Type} [MetricSpace X] (x : Scene p X) (e : W ≃ V) :
    (x.rename e).cost = x.cost := funext fun a => voters_equiv e fun v => dist (x.v v) (x.z a)

variable [Fintype C] {P : Lot C}
theorem General.of_rename (e : W ≃ V) (h : General D (p.rename e) P) : General D p P := by
  intro X _ x a
  rw [← x.rename_cost e]
  exact h X (x.rename e) a
theorem Across.of_rename {I : Set ℝ} (e : W ≃ V) (h : Across I D (p.rename e) P) :
    Across I D p P := by
  intro s hs d x a
  rw [← x.rename_cost e]
  exact h s hs d (x.rename e) a

/-- If every profile with `n` voters and `m` candidates admits a guarantee below `D`, then
some number below `D` is a guarantee for all of them. -/
theorem Exact.across_below {I : Set ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] (p : Profile V C),
      Fintype.card V = n → Fintype.card C = m → ∃ d < D, ∃ P, Across I d p P) :
    ∃ d < D, Exact.across I (fun i => i = n) m d := by
  obtain ⟨_,_,_⟩ := exists_profile hn hm
  obtain ⟨d,hd,hB⟩ := Profile.uniform_below (V := Fin n) (C := Fin m) (D := D)
    (B := fun d p => ∃ P, Across I d p P)
    (fun d p r he ⟨P,hP⟩ => ⟨P,fun s hs k x a => hP s hs k (x.report he.symm) a⟩)
    (fun _ _ _ hde ⟨P,hP⟩ => ⟨P,hP.mono hde⟩)
    (fun p => h _ _ p (Fintype.card_fin _) (Fintype.card_fin _))
  refine ⟨d,hd,?_⟩
  intro V C _ _ _ _ p hv hc
  let e := (Fintype.equivFinOfCardEq hv).symm
  let f := (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨P,hP⟩ := hB (Copies.profile (p.rename e) f)
  exact ⟨P.push f,(Copies.across _ f f.surjective hP).of_rename e⟩

end Voting
