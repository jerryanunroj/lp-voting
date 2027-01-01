import Voting.LineSplit

/-! Section 2.3. No rule does better than the benchmark `L_n` in a normed space other than
zero, even with additional candidates, distinct locations and strict comparisons. The last
statement is the remark on the margin at the end of Section 3.2. -/
noncomputable section
namespace Voting
variable {n m : ℕ} {D : ℝ}

theorem space_nontrivial (s : ℝ) {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Space s d) := by
  let i : Fin d := ⟨0,hd⟩
  refine ⟨⟨PiLp.single (expo s) i 0,PiLp.single (expo s) i 1,fun h => ?_⟩⟩
  have h' := Space.line_dist (s := s) i 0 1
  rw [h,dist_self] at h'
  norm_num at h'

theorem closest_split {j l : ℕ} (hn : 0 < n) (ht : j+l=n)
    (hj : j = n/2) (h : ((j:ℝ)+l)^2 ≤ D*((j:ℝ)^2+l^2)) : binary n ≤ D := by
  have he : (j:ℝ)+l = n := by exact_mod_cast ht
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hx : (0:ℝ) < (j:ℝ)^2+l^2 := by
    nlinarith [sq_nonneg ((j:ℝ)-l)]
  apply (mul_le_mul_iff_left₀ hx).mp
  apply le_trans _ h
  unfold binary
  split
  · rename_i h0
    rw [show l = j by omega]
    exact le_of_eq (by ring)
  · rename_i h1
    have hg : (l:ℝ) = j+1 := by exact_mod_cast (show l = j+1 by omega)
    have hi : (n:ℝ)^2+1 = 2*((j:ℝ)^2+l^2) := by rw [← he,hg]; ring
    have hc : 2/((n:ℝ)^2+1)*((j:ℝ)^2+l^2) = 1 := by
      rw [div_mul_eq_mul_div,← hi,div_self (by positivity)]
    rw [sub_mul,← hi,hc,he]
    linarith

/-- One profile gives the lower bound in every normed space, and each of its restrictions has
a metric lottery that attains it. -/
theorem obstruction (hn : 0 < n) (hm : 2 ≤ m) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Nonempty V) (_ : Fintype C) (_ : Nonempty C)
      (p : Profile V C), Fintype.card V = n ∧ Fintype.card C = m ∧
      Hereditary (binary n) p ∧
      ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] (P : Lot C) (H : ℝ),
        Fixed.OK Y H p P → binary n ≤ H := by
  let j := n/2
  let l := n-j
  let k := m-2
  have ht : j+l = n := by unfold l j; omega
  have hv : Fintype.card (Fixed.Split.People j l) = n := by simpa [Fixed.Split.People] using ht
  let _ : Nonempty (Fixed.Split.People j l) := Fintype.card_pos_iff.mp (hv.symm ▸ hn)
  refine ⟨Fixed.Split.People j l,Fixed.Split.Names k,inferInstance,inferInstance,
    inferInstance,inferInstance,Fixed.Split.profile k j l,hv,?_,?_,?_⟩
  · simp [Fixed.Split.Names,k]; omega
  · rw [← ht]
    exact Fixed.Split.hereditary k j l
  · intro Y _ _ _ P H h
    exact closest_split hn ht rfl (Fixed.Split.bound k j l h)

namespace Fixed
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] {T : ℕ → Prop}

/-- The line lower bound with distinct locations and strict comparisons. -/
theorem lower (hn : 0 < n) (hm : 2 ≤ m) (ht : T n) : binary n ≤ value Y T m := by
  obtain ⟨V,C,_,_,_,_,p,hv,hc,_,h⟩ := obstruction hn hm
  refine le_value fun d hd => ?_
  obtain ⟨P,hP⟩ := hd V C p (by rwa [hv]) hc
  exact h Y P d hP

end Fixed

/-- The transfer theorem fails at `D = 2`. For an even electorate there is a profile on
which every restriction admits a metric lottery guaranteeing two, but no lottery guarantees
less than two in `ℓ_s^d` for any `s` and any `d ≥ 1`. -/
theorem margin_needed (hn : 0 < n) (he : Even n) (hm : 2 ≤ m) :
    ∃ (V C : Type) (_ : Fintype V) (_ : Nonempty V) (_ : Fintype C) (_ : Nonempty C)
      (p : Profile V C), Fintype.card V = n ∧ Fintype.card C = m ∧ Hereditary 2 p ∧
      ∀ (s : ℝ) (d : ℕ), 1 ≤ d → ∀ (P : Lot C) (H : ℝ),
        (∀ (x : Scene p (Space s d)) a, P.E x.cost ≤ H * x.cost a) → 2 ≤ H := by
  obtain ⟨V,C,_,_,_,_,p,hv,hc,hp,h⟩ := obstruction hn hm
  have e : binary n = 2 := by rw [binary,ite_eq_left (Nat.even_iff.mp he)]
  rw [e] at hp h
  refine ⟨V,C,inferInstance,inferInstance,inferInstance,inferInstance,p,hv,hc,hp,
    fun s d hd P H hg => ?_⟩
  have := space_nontrivial s hd
  exact h (Space s d) P H fun x _ a => hg x a

end Voting
