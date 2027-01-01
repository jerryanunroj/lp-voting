import Voting.Stable
import Voting.Model

/-! Theorem 3(a) for one profile. An embedding of finite sets of points transfers
guarantees between norms. -/
noncomputable section
namespace Voting
variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C]

/-- If all finite sets of points of `ℓ_r` embed in `ℓ_s`, a guarantee in `ℓ_s` is a guarantee
in `ℓ_r`. -/
theorem InLp.of_embed {s r D : ℝ} {p : Profile V C} {P : Lot C} (h : InLp s D p P)
    (he : ∀ (d : ℕ) (x : Fin (Fintype.card (V ⊕ C)) → Space r d), ∃ (d' : ℕ)
      (y : Fin (Fintype.card (V ⊕ C)) → Space s d'), ∀ i j, dist (y i) (y j) = dist (x i) (x j)) :
    InLp r D p P := by
  intro d x a
  let f := Fintype.equivFin (V ⊕ C)
  obtain ⟨d',y,hy⟩ := he d (Sum.elim x.v x.z ∘ f.symm)
  have hd (v c) : dist (y (f (.inl v))) (y (f (.inr c))) = dist (x.v v) (x.z c) := by
    rw [hy]; simp
  let y' : Scene p (Space s d') := ⟨fun v => y (f (.inl v)),fun c => y (f (.inr c)),
    fun i b c hbc => by rw [hd,hd]; exact x.comp i b c hbc⟩
  have hc : y'.cost = x.cost := funext fun c => Lot.congr _ fun v => hd v c
  simpa only [hc] using h d' y' a

theorem InLp.up {s r D : ℝ} (hs : 1 ≤ s) (hr : s ≤ r) (h2 : r ≤ 2) {p : Profile V C}
    {P : Lot C} (h : InLp s D p P) : InLp r D p P :=
  h.of_embed fun _ x => ⟨_,embed_between hs hr h2 x⟩

theorem InLp.two {s D : ℝ} (hs : 1 ≤ s) {p : Profile V C} {P : Lot C} (h : InLp s D p P) :
    InLp 2 D p P :=
  h.of_embed fun _ x => ⟨_,embed_two hs x⟩

end Voting
