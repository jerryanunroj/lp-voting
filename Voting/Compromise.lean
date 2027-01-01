import Voting.Seven

/-! Section 7.3. The three groups with a compromise candidate. The orientation
reverses the order of its signed weight and each rival's weight. -/
noncomputable section
namespace Voting.Example
open Label

private theorem compare_neg {r s n q u v b : ℝ} (hb : 0 < b)
    (hr : b ≤ r) (hs : 0 ≤ s) (hn : 0 < n) (hn' : n ≤ 8*b/3)
    (h0 : 0 < 2*(n^2-r*s)) (he : 2*(n^2-r*s)*q = r*u-s*v)
    (hu : u ≤ 0) (hv : b*u-s*v ≤ -2*b^2/3) :
    q ≤ -b^2/(3*n^2) ∧ -b^2/(3*n^2) ≤ -3/64 := by
  have h1 : 2*(n^2-r*s)*q ≤ -2*b^2/3 := by
    linarith [mul_le_mul_of_nonpos_right hr hu]
  have hq : q ≤ 0 := nonpos_of_mul_nonpos_right
    (h1.trans (by linarith [sq_nonneg b])) h0
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hb.le.trans hr) hs) hq],
    by linarith [pow_le_pow_left₀ hn.le hn' 2]⟩

variable {a b d : ℕ} [Nonempty (Person (b+d) b a)]

theorem reversal (ha : 0 < a) (hd : d ≤ a) (hb : 3*a ≤ b) :
    let p := election (b+d) b a
    Tri.equalizer p 2 C - min (Tri.equalizer p 2 A) (Tri.equalizer p 2 B)
      ≤ -(b:ℝ)^2/(3*Tri.n p^2) ∧
    -(b:ℝ)^2/(3*Tri.n p^2) ≤ -3/64 ∧
    3*Tri.phi p 2 ≤ -3*(a:ℝ)/32 := by
  let p := election (b+d) b a
  have h1 : (0:ℝ) < a := by exact_mod_cast ha
  have h2 : (d:ℝ) ≤ a := by exact_mod_cast hd
  have h3 : 3*(a:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  have hn : Tri.n p = (a:ℝ)+2*b+d := by unfold p; rw [n_eq]; push_cast; ring
  have hu : Tri.n p ≤ 8*(b:ℝ)/3 := by linarith
  obtain ⟨f,g,h,i,j,k⟩ := places (b+d) b a
  have hC : Tri.imb p C = (a:ℝ) := by rw [Tri.imb,h,k,sub_zero]
  have hA : Tri.imb p A = (d:ℝ)-a := by rw [Tri.imb,f,i]; push_cast; ring
  have hB : Tri.imb p B = -(d:ℝ) := by rw [Tri.imb,g,j]; push_cast; ring
  have ui : Tri.score p C ≤ -(2*(b:ℝ)/3)-d := by
    rw [Tri.score,hC,hn,h]; linarith
  have uj : 0 ≤ Tri.score p A := by
    rw [Tri.score,hA,hn,f]; push_cast; linarith
  have uk : -(d:ℝ) ≤ Tri.score p B := by
    rw [Tri.score,hB,hn,g]; linarith
  have hr : Tri.cyclic p C A B = b := (cycles (b+d) b a).1
  have hs : Tri.cyclic p C B A = (a:ℝ)+b+d := by
    rw [(cycles (b+d) b a).2]; push_cast; ring
  have h4 : Tri.score p C ≤ 0 := by linarith
  have h5 := Tri.cyclic_nn p C B A
  have h6 := Tri.cyclic_nn p C A B
  have hj := compare_neg hp hr.ge h5 (Tri.npos p) hu (orderCAB.den_pos p)
    (orderCAB.compare p) h4 (by
      linarith [mul_le_mul_of_nonneg_left ui hp.le,mul_nonneg h5 uj,mul_nonneg hp.le hd0])
  have hk := compare_neg hp (show (b:ℝ) ≤ Tri.cyclic p C B A by linarith) h6 (Tri.npos p)
    hu (orderCAB.swap.den_pos p) (orderCAB.swap.compare p) h4 (by
      rw [hr]; linarith [mul_le_mul_of_nonneg_left ui hp.le,mul_le_mul_of_nonneg_left uk hp.le])
  have h7 := orderCAB.balance_eq p
  rw [hC,hA,hB] at h7
  refine ⟨?_,hj.2,?_⟩
  · change Tri.equalizer p 2 C - min (Tri.equalizer p 2 A) (Tri.equalizer p 2 B) ≤ _
    rw [min_def]; split
    · exact hj.1
    · exact hk.1
  · change 3*Tri.phi p 2 ≤ _
    linarith only [h7,mul_le_mul_of_nonneg_left (hj.1.trans hj.2) (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left (hk.1.trans hk.2) hd0]

theorem compromise_bound (ha : 0 < a) (hd : d ≤ a) (hb : 3*a ≤ b)
    {D : ℝ} {P : Lot Label} (h : General D (election (b+d) b a) P) :
    2+(a:ℝ)/(32*Tri.n (election (b+d) b a)) ≤ D := by
  let p := election (b+d) b a
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  have hz : 3*Tri.phi p 2 ≤ -3*(a:ℝ)/32 := (reversal ha hd hb).2.2
  obtain ⟨ho,hr,_⟩ := Tri.root_test p size (by linarith)
  apply le_trans _ (hr.trans (ho.2 D P h))
  have hn := Tri.npos p
  change 2+(a:ℝ)/(32*Tri.n p) ≤ _
  field_simp
  linarith

/-- A profile for every electorate of at least seven voters. -/
theorem family (n : ℕ) (hn : 7 ≤ n) :
    ∃ a b d : ℕ, a = n/7 ∧ a+2*b+d = n ∧ 0 < a ∧ d ≤ 1 ∧ d ≤ a ∧
      3*a ≤ b ∧ n ≤ 13*a ∧ ∃ (_ : Nonempty (Person (b+d) b a)), ∀ (D : ℝ) (P : Lot Label),
      General D (election (b+d) b a) P → 2+1/416 ≤ D := by
  let a := n/7
  let b := (n-a)/2
  let d := n-a-2*b
  have ha : 0 < a := by unfold a; omega
  have hb : 3*a ≤ b := by unfold b a; omega
  have hf : d ≤ 1 := by unfold d b; omega
  have hd : d ≤ a := by omega
  have he : a+2*b+d = n := by unfold d b a; omega
  have hm : n ≤ 13*a := by unfold a; omega
  have hne : Nonempty (Person (b+d) b a) := ⟨.inr (.inr ⟨0,ha⟩)⟩
  refine ⟨a,b,d,rfl,he,ha,hf,hd,hb,hm,hne,?_⟩
  intro D P h
  apply le_trans _ (compromise_bound ha hd hb h)
  have ht : Tri.n (election (b+d) b a) = n := by
    unfold Tri.n; rw [card]; exact_mod_cast (show b+d+b+a = n by omega)
  rw [ht]
  have hn' : 0 < (n:ℝ) := by positivity
  have hg : (n:ℝ) ≤ 13*a := by exact_mod_cast hm
  field_simp
  linarith

end Voting.Example
