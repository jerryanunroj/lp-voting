import Voting.Model

/-! The exact binary threshold and the electorate lattice. All vote shares
here are computed under the uniform law. -/
noncomputable section
namespace Voting

def binary (n : ℕ) : ℝ := if n % 2 = 0 then 2 else 2 - 2/((n:ℝ)^2+1)
def turnout (n : ℕ) : ℝ := 1 - 1/(n:ℝ)
def star (p : ℝ) := p^2/(p^2+(1-p)^2)

variable {n : ℕ} {p : ℝ}

theorem turnout_bounds (hn : 0 < n) : 0 ≤ turnout n ∧ turnout n ≤ 1 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold turnout
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)),
    sub_le_self _ (by positivity)⟩

theorem binary_floor (hn : 0 < n) : 1 + turnout n ≤ binary n := by
  unfold binary turnout
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  split
  · linarith [one_div_pos.mpr hp]
  · have he : (2:ℝ)/(n^2+1) ≤ 1/n := by
      rw [div_le_div_iff₀ (by positivity) hp]
      nlinarith [sq_nonneg ((n:ℝ)-1)]
    linarith

theorem binary_one (hn : 0 < n) : 1 ≤ binary n :=
  le_trans (le_add_of_nonneg_right (turnout_bounds hn).1) (binary_floor hn)

theorem binary_two (n : ℕ) : binary n ≤ 2 := by
  unfold binary
  split
  · exact le_rfl
  · exact sub_le_self _ (by positivity)

theorem voters_grid {V : Type} [Fintype V] [Nonempty V] (A : V → Prop) :
    ∃ a : ℕ, a ≤ Fintype.card V ∧
      (voters V).law A * (Fintype.card V:ℝ) = (a:ℝ) := by
  classical
  let s := Finset.univ.filter A
  have hp : (Fintype.card V:ℝ) ≠ 0 := by positivity
  refine ⟨s.card,Finset.card_le_univ _,?_⟩
  rw [Lot.prob,Lot.E,Finset.sum_mul]
  have eq (v : V) : (voters V).w v * bit (A v) * (Fintype.card V:ℝ) =
      if A v then (1:ℝ) else 0 := by
    by_cases h : A v <;> simp [voters,bit,h,hp]
  simp_rw [eq]
  rw [← Finset.sum_filter]
  simp [s]

theorem rounded {d : ℕ} (hd : 0 < d) (hn : 0 < n)
    {a : ℕ} (he : p * n = (a:ℝ)) (hw : 1-1/(d:ℝ) < p) :
    1-turnout n / d ≤ p := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : d * n < d * a + n := by
    have hh : (1-p)*(d:ℝ) < 1 :=
      (lt_div_iff₀ hd').mp (by linarith)
    have h : (d:ℝ)*n < d*a+n := by
      linarith [mul_lt_mul_of_pos_right hh hn',congrArg (fun x : ℝ => d*x) he]
    exact_mod_cast h
  have h2 : (d:ℝ)*n+1 ≤ d*a+n := by exact_mod_cast Nat.succ_le_of_lt h1
  suffices (1-p)*d ≤ turnout n from by linarith [(le_div_iff₀ hd').mpr this]
  unfold turnout
  rw [le_sub_comm,div_le_iff₀ hn']
  linarith [congrArg (fun x : ℝ => d*x) he]

theorem denom_pos (p : ℝ) : 0 < p^2 + (1-p)^2 := by nlinarith [sq_nonneg (2*p-1)]
theorem star_nn (p : ℝ) : 0 ≤ star p := div_nonneg (sq_nonneg p) (denom_pos p).le
theorem star_le (p : ℝ) : star p ≤ 1 :=
  (div_le_iff₀ (denom_pos p)).mpr (by nlinarith [sq_nonneg (1-p)])
theorem star_flip (p : ℝ) : star (1-p) = 1-star p := by
  unfold star
  rw [sub_sub_cancel,add_comm ((1-p)^2)]
  have hp := (denom_pos p).ne'
  field_simp
  ring

theorem binary_grid (hn : 0 < n) {a : ℕ} (he : p*n = (a:ℝ)) :
    1 ≤ binary n * (p^2+(1-p)^2) := by
  unfold binary
  split
  · nlinarith [sq_nonneg (2*p-1)]
  · rename_i ho
    have gap : 1 ≤ ((n:ℝ)*(2*p-1))^2 := by
      rcases (show 2*a+1 ≤ n ∨ n+1 ≤ 2*a by omega) with ha|ha
      · have h : 2*(a:ℝ)+1 ≤ n := by exact_mod_cast ha
        have hu : (n:ℝ)*(2*p-1) ≤ -1 := by linarith
        nlinarith
      · have h : (n:ℝ)+1 ≤ 2*a := by exact_mod_cast ha
        have hu : 1 ≤ (n:ℝ)*(2*p-1) := by linarith
        nlinarith
    have hp : 0 < (n:ℝ)^2+1 := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← mul_assoc,mul_sub,mul_div_cancel₀ _ hp.ne']
    linarith

end Voting
