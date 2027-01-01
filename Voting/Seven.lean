import Voting.SmallThree
import Voting.Example

/-! Section 7.2. Exact value of the seven-ballot example. These are the first and
last counts, pairwise votes and row weights of the actual profile. -/
noncomputable section
namespace Voting.Example
open Label
variable (x y z : ℕ)

theorem orderCAB : Tri.Three C A B :=
  ⟨by decide,by decide,by decide,by intro i; cases i <;> simp⟩
theorem orderABC : Tri.Three A B C := orderCAB.rotate

theorem places :
    Tri.firsts (election x y z) A = x ∧ Tri.firsts (election x y z) B = y ∧
    Tri.firsts (election x y z) C = z ∧ Tri.lasts (election x y z) A = (y:ℝ)+z ∧
    Tri.lasts (election x y z) B = x ∧ Tri.lasts (election x y z) C = 0 := by
  simp only [Tri.firsts,Tri.lasts,Tri.cnt,
    Tri.Three.first_iff _ _ _ _ orderABC,Tri.Three.first_iff _ _ _ _ orderABC.rotate,
    Tri.Three.first_iff _ _ _ _ orderCAB,Tri.Three.last_iff _ _ _ _ orderABC,
    Tri.Three.last_iff _ _ _ _ orderABC.rotate,Tri.Three.last_iff _ _ _ _ orderCAB,
    Person,Fintype.sum_sum_type]
  norm_num [Profile.pref,election,row,rank,bit]

theorem cycles :
    Tri.cyclic (election x y z) C A B = y ∧
    Tri.cyclic (election x y z) C B A = (x:ℝ)+z := by
  simp only [Tri.cyclic,Tri.votes,Tri.cnt,Tri.place,Person,Fintype.sum_sum_type]
  norm_num [Profile.pref,election,row,rank,bit,add_comm]

theorem n_eq : Tri.n (election x y z) = (x:ℝ)+y+z := by
  unfold Tri.n; rw [card]; push_cast; rfl

variable [Nonempty (Person x y z)]
theorem votes_eq (a b : Label) : Tri.wins (election x y z) a b = entry x y z a b := by
  have h := G_eq x y z a b
  unfold G at h
  rw [show (x:ℝ)+y+z = Fintype.card (Person x y z) by rw [card]; push_cast; rfl,
    voters_sum] at h
  exact h

def seven := election 3 3 1

theorem seven_weights : Tri.weight seven A = 16/37 ∧ Tri.weight seven B = 12/37 ∧
    Tri.weight seven C = 9/37 ∧ Tri.price seven = 91/37 := by
  have h (i) := Tri.weight_row seven i
  have ht := Tri.weight_total seven
  rw [orderABC.sum] at ht
  have ha := h A
  have hb := h B
  have hc := h C
  simp only [Tri.H,orderABC.sum,Tri.diff,seven,votes_eq,entry,n_eq,Nat.cast_ofNat,
    Nat.cast_one] at ha hb hc ht ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,ht]

theorem seven_stats : Tri.phi seven 2 = -2/37 ∧ Tri.slope seven = 166/37 := by
  obtain ⟨ha,hb,hc,he⟩ := seven_weights
  obtain ⟨h1,h2,h3,_⟩ := places 3 3 1
  have ht : Tri.topPrice seven = 93/37 := by
    rw [Tri.topPrice,orderABC.sum,ha,hb,hc]
    unfold seven
    rw [h1,h2,h3]; norm_num
  rw [Tri.affine,Tri.slope_eq,he,ht]
  norm_num [seven,n_eq]

theorem seven_optimal : Tri.Optimal seven (2+1/83) := by
  have h := (Tri.root_test seven size (by rw [seven_stats.1]; norm_num)).1
  rw [Tri.root,seven_stats.1,seven_stats.2] at h
  norm_num at h ⊢
  exact h

end Voting.Example
