import Voting.Repair
import Voting.Prices

/-! Section 7.2. The three-candidate test, uniqueness at the crossing,
and the exact optimum on every profile with nonpositive margin at two. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting.Tri
variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C) {D : ℝ}

theorem feasible_of_phi (hc : Fintype.card C = 3) (hd : binary (Fintype.card V) ≤ D)
    (hp : 0 ≤ phi p D) : ∃ P, General D p P := by
  obtain ⟨P,r,hm⟩ := max_margin p D
  have hD := (binary_one (Fintype.card_pos (α := V))).trans hd
  refine ⟨P,(six hc hD).mpr ?_⟩
  suffices hr : 0 ≤ r from fun i => ⟨hr.trans (hm.1 i).1,hr.trans (hm.1 i).2⟩
  by_contra! hr
  let s := univ.filter (fun a => A p D P.w a = r)
  have mem (i : C) : i ∈ s ↔ A p D P.w i = r := by simp [s]
  by_cases hall : ∀ i, A p D P.w i = r
  · exact hr.not_ge ((unique p P.total hall).2.symm ▸ hp)
  by_cases hs : s.Nonempty
  · have hcard : s.card ≤ 2 := by
      have hlt : s ⊂ univ := ssubset_iff_of_subset (subset_univ _) |>.mpr (by
        push Not at hall
        obtain ⟨i,hi⟩ := hall
        exact ⟨i,mem_univ _,(mem i).not.mpr hi⟩)
      have hh := card_lt_card hlt
      rw [card_univ,hc] at hh
      omega
    obtain ⟨Q,ha,hb⟩ := repair_first p hd s hs hcard
    refine hm.no_improvement Q (fun i hi => hr.trans_le (ha i ((mem i).mpr hi))) ?_
    intro i hi
    have hn : i ∉ s := fun he => not_both p hc hd P i
      (((mem i).mp he).trans_lt hr) (hi.trans_lt hr)
    exact hr.trans_le (hb i hn)
  · obtain ⟨Q,hq⟩ := repair_last p hc hd
    exact hm.no_improvement Q (fun i hi => (hs ⟨i,(mem i).mpr hi⟩).elim)
      (fun i _ => hr.trans_le (hq i))

theorem weighted_nonneg {P : Lot C} (hw : ∀ i, 0 ≤ weight p i) (h : General D p P) :
    0 ≤ phi p D := by
  rw [← weighted_phi p D P.total]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (A_test h i)

theorem lower_binary {m : ℕ} (h : 2 ≤ m) : 9/5 ≤ binary m := by
  unfold binary
  split
  · norm_num
  · have h3 : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    have h4 : (2:ℝ)/(m^2+1) ≤ 1/5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- The three-candidate test. -/
theorem cross (hc : Fintype.card C = 3) (hn : 2 ≤ Fintype.card V)
    (hd : binary (Fintype.card V) ≤ D) (hu : D ≤ 3) :
    (∃ P, General D p P) ↔ 0 ≤ phi p D := by
  refine ⟨?_,feasible_of_phi p hc hd⟩
  rintro ⟨P,hP⟩
  by_contra! h
  exact h.not_ge (weighted_nonneg p
    (fun i => (weight_pos p hc ((lower_binary hn).trans hd) hu h.le i).le) hP)

/-- At equality the equalizer is the only feasible lottery. -/
theorem at_crossing (hc : Fintype.card C = 3) (hn : 2 ≤ Fintype.card V)
    (hd : binary (Fintype.card V) ≤ D) (hu : D ≤ 3) (hz : phi p D = 0) :
    (∃ P, General D p P) ∧ ∀ P, General D p P → P.w = equalizer p D := by
  refine ⟨(cross p hc hn hd hu).mpr hz.ge,?_⟩
  intro P hP
  have hw := weight_pos p hc ((lower_binary hn).trans hd) hu hz.le
  have he := (weighted_phi p D P.total).trans hz
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i).le (A_test hP i))).mp he
  exact (unique p (z := 0) P.total fun i =>
    (mul_eq_zero.mp (hh i (mem_univ i))).resolve_left (hw i).ne').1

def Optimal (D : ℝ) := (∃ P, General D p P) ∧ ∀ d P, General d p P → D ≤ d
def root := 2-phi p 2 / slope p

/-- Equation (roottest). -/
theorem root_test (hc : Fintype.card C = 3) (hz : phi p 2 ≤ 0) :
    Optimal p (root p) ∧ 2-phi p 2/n p ≤ root p ∧ root p ≤ 3 := by
  have hw := weight_pos p hc (by norm_num) (by norm_num) hz
  obtain ⟨hpos,hle⟩ := slope_bounds p hc hw
  have hl : 2 ≤ root p := by unfold root; linarith [div_nonpos_of_nonpos_of_nonneg hz hpos.le]
  have h0 : phi p (root p) = 0 := by
    rw [at_two,root]
    field_simp
    ring
  have hmin (d : ℝ) (P : Lot C) (hP : General d p P) : root p ≤ d := by
    have h := weighted_nonneg p (fun i => (hw i).le) hP
    rw [at_two p d] at h
    unfold root
    rw [sub_le_comm,le_div_iff₀ hpos]
    linarith
  obtain ⟨P,hP⟩ := metric_three V C p
  refine ⟨⟨feasible_of_phi p hc ((binary_two _).trans hl) h0.ge,hmin⟩,?_,hmin 3 P hP⟩
  unfold root
  apply sub_le_sub_left
  rw [div_le_div_iff₀ hpos (npos p)]
  exact mul_le_mul_of_nonpos_left hle hz

theorem above_two (hc : Fintype.card C = 3) (hn : 2 ≤ Fintype.card V) :
    (∃ d, 2 < d ∧ ∀ e P, General e p P → d ≤ e) ↔ phi p 2 < 0 := by
  constructor
  · rintro ⟨d,hd,h⟩
    by_contra! hz
    obtain ⟨P,hP⟩ := (cross p hc hn (binary_two _) (by norm_num)).mpr hz
    exact hd.not_ge (h _ _ hP)
  intro h
  obtain ⟨h1,h2,_⟩ := root_test p hc h.le
  exact ⟨root p,
    (show 2 < 2-phi p 2/n p by linarith [div_neg_of_neg_of_pos h (npos p)]).trans_le h2,h1.2⟩

end Voting.Tri
