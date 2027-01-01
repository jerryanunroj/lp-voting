import Voting.Fixed
import Voting.TopTwo

/-! Section 2.3. A strict line obstruction with arbitrary bloc sizes and arbitrarily
many extra candidates. The same ballots witness the hereditary hypothesis. -/
noncomputable section
namespace Voting.Fixed.Split
open Filter Topology
variable (k j l : ℕ)
abbrev People := Fin j ⊕ Fin l
abbrev Names := Bool ⊕ Fin k
def bloc : People j l → Bool
  | .inl _ => false
  | .inr _ => true

def rank (u : Bool) : Names k → ℕ
  | .inl b => if b = u then 0 else 1
  | .inr i => 2+i.val

theorem injective (u : Bool) : Function.Injective (rank k u) := by
  rintro (a|a) (b|b) h
  · cases u <;> cases a <;> cases b <;> simp [rank] at *
  · simp only [rank] at h
    split at h <;> omega
  · simp only [rank] at h
    split at h <;> omega
  · simp only [rank] at h
    simp [Fin.ext (show a.val = b.val by omega)]

def profile : Profile (People j l) (Names k) where
  rank v := rank k (bloc j l v)
  inj v := injective k (bloc j l v)

theorem hereditary [Nonempty (People j l)] :
    Hereditary (binary (j+l)) (profile k j l) := by
  have h := Two.hereditary (profile k j l) (fun i => bloc j l i = true) (by
    intro i i' hi
    have he : bloc j l i = bloc j l i' := by
      cases e : bloc j l i <;> cases e' : bloc j l i' <;> simp_all
    simp [profile,he])
  simpa [People] using h

def cand : Names k → ℝ
  | .inl false => -1
  | .inl true => 1
  | .inr i => 4+i.val

def loc (a : Bool) (t : ℝ) (u : Bool) : ℝ :=
  if u then (if a then 1 else t) else (if a then -t else -1)

theorem ordered (a : Bool) (t : ℝ) (h : 0 < t) (ht : t < 1)
    (u : Bool) (b c : Names k) (he : rank k u b < rank k u c) :
    dist (loc a t u) (cand k b) < dist (loc a t u) (cand k c) := by
  have hl : -1 ≤ loc a t u ∧ loc a t u ≤ 1 := by
    cases a <;> cases u <;> simp [loc] <;> constructor <;> linarith
  rw [Real.dist_eq,Real.dist_eq]
  rcases b with b|b <;> rcases c with c|c
  · cases a <;> cases u <;> cases b <;> cases c <;>
      norm_num [rank,loc,cand] at * <;> apply abs_lt.mpr <;>
      constructor <;> linarith [le_abs_self (t+1),neg_le_abs (t+1),neg_le_abs (-t-1)]
  · have hx : -1 ≤ cand k (.inl b) ∧ cand k (.inl b) ≤ 1 := by cases b <;> norm_num [cand]
    have hy : 4 ≤ cand k (.inr c) := by simp [cand]
    exact lt_of_lt_of_le (b := 3) (abs_lt.mpr ⟨by linarith,by linarith⟩)
      (by linarith [neg_le_abs (loc a t u - cand k (.inr c))])
  · simp only [rank] at he
    split at he <;> omega
  · have hf : b.val < c.val := by simpa only [rank,add_lt_add_iff_left] using he
    have hr : (b.val:ℝ) < c.val := Nat.cast_lt.mpr hf
    have hx : 4 ≤ cand k (.inr b) := by simp [cand]
    have hy : cand k (.inr b) < cand k (.inr c) := by simpa [cand] using hr
    rw [abs_of_neg (by linarith : loc a t u - cand k (.inr b) < 0),
      abs_of_neg (by linarith : loc a t u - cand k (.inr c) < 0)]
    linarith

def scene (a : Bool) (t : ℝ) (h : 0 < t) (ht : t < 1) : Scene (profile k j l) ℝ where
  v v := loc a t (bloc j l v)
  z := cand k
  comp v b c hb := by
    rcases (show rank k (bloc j l v) b ≤ rank k (bloc j l v) c from hb).eq_or_lt with e|e
    · rw [(profile k j l).inj v e]
    · exact (ordered k a t h ht _ _ _ e).le

def bill (a : Bool) (t : ℝ) (b : Names k) :=
  (j:ℝ) * dist (loc a t false) (cand k b) + l * dist (loc a t true) (cand k b)

theorem own (a : Bool) : bill k j l a 0 (.inl a) = if a then (j:ℝ) else l := by
  cases a <;> norm_num [bill,cand,loc,Real.dist_eq]

theorem column (b : Names k) :
    ((j:ℝ)+l)^2 ≤ l * bill k j l false 0 b + j * bill k j l true 0 b := by
  rcases b with b|b
  · cases b <;> norm_num [bill,cand,loc,Real.dist_eq] <;> linarith
  · have hc : 4 ≤ cand k (.inr b) := by simp [cand]
    have hh (u : Bool) : (j:ℝ)+l ≤ bill k j l u 0 (.inr b) := by
      have hu (d : Bool) : 1 ≤ dist (loc u 0 d) (cand k (.inr b)) := by
        apply le_trans _ (neg_le_abs _)
        cases d <;> cases u <;> simp [loc] <;> linarith
      exact add_le_add (le_mul_of_one_le_right (by positivity) (hu false))
        (le_mul_of_one_le_right (by positivity) (hu true))
    linarith [mul_le_mul_of_nonneg_left (hh false) (Nat.cast_nonneg (α := ℝ) l),
      mul_le_mul_of_nonneg_left (hh true) (Nat.cast_nonneg (α := ℝ) j)]

variable [Nonempty (People j l)]

theorem avg (a : Bool) (t : ℝ) (h : 0 < t) (ht : t < 1) (b : Names k) :
    (Fintype.card (People j l):ℝ) * (scene k j l a t h ht).cost b = bill k j l a t b := by
  rw [cost_sum]
  simp [People,scene,bloc,Fintype.sum_sum_type,bill]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
  {D : ℝ} {P : Lot (Names k)}

theorem constraint (a : Bool) (hg : OK Y D (profile k j l) P) :
    P.E (bill k j l a 0) ≤ D * bill k j l a 0 (.inl a) := by
  have hcont (b : Names k) : Continuous (fun t => bill k j l a t b) := by
    cases a <;> simp only [bill,loc,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  have hc : Continuous (fun t => P.E (bill k j l a t)) := by
    unfold Lot.E
    exact continuous_finsetSum _ fun b _ => continuous_const.mul (hcont b)
  apply le_of_tendsto_of_tendsto ((hc.tendsto _).comp eta_zero)
    (((hcont (.inl a)).tendsto _).comp eta_zero |>.const_mul D)
  filter_upwards [eta_zero.eventually_lt_const one_pos] with n hn
  let x := scene k j l a (eta n) (eta_pos n) hn
  have hs (i b c) (hne : b ≠ c) (hb : (profile k j l).pref i b c) :
      dist (x.v i) (x.z b) < dist (x.v i) (x.z c) :=
    ordered k a (eta n) (eta_pos n) hn _ _ _
      (lt_of_le_of_ne hb fun he => hne ((profile k j l).inj i he))
  have he := mul_le_mul_of_nonneg_left (on_real hg x hs (.inl a))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (People j l)))
  rw [← Lot.mul,mul_left_comm _ D] at he
  unfold x at he
  simp_rw [avg] at he
  exact he

theorem bound (hg : OK Y D (profile k j l) P) :
    ((j:ℝ)+l)^2 ≤ D*((j:ℝ)^2+l^2) := by
  have h0 := constraint k j l false hg
  have h1 := constraint k j l true hg
  simp only [own,Bool.false_eq_true,ite_false,ite_true] at h0 h1
  have h2 := P.ge (column k j l)
  rw [Lot.add,Lot.mul,Lot.mul] at h2
  linarith [mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) l),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) j)]

end Voting.Fixed.Split
