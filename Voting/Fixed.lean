import Voting.Distinct
import Voting.SizeTools

/-! Sections 2.3 and 7. Optima in one normed space, with or without distinct locations and
strict comparisons. The optimum on a space can be tested against any isometric line. -/
noncomputable section
namespace Voting
namespace Fixed

variable {Y V C : Type} [Fintype V] [Nonempty V] [Fintype C] {p : Profile V C}

/-- A guarantee in the space `Y` for distinct locations and strict comparisons. -/
def OK (Y : Type) [MetricSpace Y] (D : ℝ) (p : Profile V C) (P : Lot C) :=
  ∀ x : Scene p Y, x.strict → ∀ a, P.E x.cost ≤ D * x.cost a

def bound (Y : Type) [MetricSpace Y] (T : ℕ → Prop) (m : ℕ) (D : ℝ) :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), T (Fintype.card V) → Fintype.card C = m → ∃ P, OK Y D p P
/-- The optimum in `Y` for distinct locations and strict comparisons. -/
def value (Y : Type) [MetricSpace Y] (T : ℕ → Prop) (m : ℕ) :=
  sInf {d : ℝ | bound Y T m d}

/-- Arbitrary locations and weak comparisons. -/
def weak (Y : Type) [MetricSpace Y] (T : ℕ → Prop) (m : ℕ) (D : ℝ) :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), T (Fintype.card V) → Fintype.card C = m →
      ∃ P : Lot C, ∀ (x : Scene p Y) (a : C), P.E x.cost ≤ D*x.cost a
/-- The optimum in `Y` for all realizations. -/
def weakValue (Y : Type) [MetricSpace Y] (T : ℕ → Prop) (m : ℕ) :=
  sInf {D | weak Y T m D}

variable {D : ℝ} {P : Lot C} {T : ℕ → Prop} {n m : ℕ}

theorem weak_bound [MetricSpace Y] (h : weak Y T m D) : bound Y T m D := by
  intro V C _ _ _ _ p hv hc
  obtain ⟨P,hP⟩ := h _ _ p hv hc
  exact ⟨P,fun x _ => hP x⟩

theorem weak_from_met [MetricSpace Y] (h : Exact.met T m D) : weak Y T m D := by
  intro V C _ _ _ _ p hv hc
  obtain ⟨P,hP⟩ := h _ _ p hv hc
  exact ⟨P,hP Y⟩

theorem weak_from_lp {s : ℝ} (d : ℕ) (h : Exact.lp s T m D) : weak (Space s d) T m D := by
  intro V C _ _ _ _ p hv hc
  obtain ⟨P,hP⟩ := h _ _ p hv hc
  exact ⟨P,hP d⟩

theorem three [MetricSpace Y] : weak Y T m 3 := weak_from_met (Exact.three T m)

theorem le_value [MetricSpace Y] (h : ∀ d, bound Y T m d → D ≤ d) : D ≤ value Y T m :=
  le_csInf ⟨3,weak_bound three⟩ h

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]

variable (Y) in
/-- Every normed space other than zero contains a line. -/
theorem line : ∃ f : ℝ → Y, Isometry f := by
  obtain ⟨u,hu⟩ := exists_norm_eq Y zero_le_one
  refine ⟨fun t => t • u,Isometry.of_dist_eq fun a b => ?_⟩
  rw [dist_eq_norm,← sub_smul,norm_smul,hu,mul_one,dist_eq_norm]

/-- A guarantee in `Y` holds for realizations on the line with strict comparisons, even if
some locations coincide. -/
theorem on_real (h : OK Y D p P) (x : Scene p ℝ)
    (hs : ∀ i b c, b ≠ c → p.pref i b c → dist (x.v i) (x.z b) < dist (x.v i) (x.z c))
    (a : C) : P.E x.cost ≤ D * x.cost a := by
  obtain ⟨f,hf⟩ := line Y
  have hy (i b c) (hne : b ≠ c) (he : p.pref i b c) :
      dist ((x.map f hf).v i) ((x.map f hf).z b) < dist ((x.map f hf).v i) ((x.map f hf).z c) := by
    change dist (f _) (f _) < dist (f _) (f _)
    rw [hf.dist_eq,hf.dist_eq]
    exact hs i b c hne he
  by_contra! hn
  obtain ⟨z,hz,hg⟩ := separate_actors (x.map f hf) hy P D a (by rwa [x.map_cost f hf])
  exact hg.not_ge (h z hz a)

theorem one (hn : 0 < n) (hm : 0 < m) (h : bound Y T m D) (ht : T n) : 1 ≤ D := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let p : Profile (Fin n) (Fin m) := ⟨fun _ i => i.val,fun _ => Fin.val_injective⟩
  let z (b : Fin m) : ℝ := 1 + b.val
  have hg (b : Fin m) : dist (0:ℝ) (z b) = 1 + b.val := by
    rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg (by unfold z; positivity)]
  let x : Scene p ℝ := {
    v := fun _ => 0, z := z
    comp := fun _ b c he => by rw [hg,hg]; exact add_le_add_right (Nat.cast_le.mpr he) _ }
  have hs (i b c) (hne : b ≠ c) (he : p.pref i b c) :
      dist (x.v i) (x.z b) < dist (x.v i) (x.z c) := by
    change dist (0:ℝ) (z b) < dist (0:ℝ) (z c)
    rw [hg,hg]
    exact add_lt_add_right (Nat.cast_lt.mpr (lt_of_le_of_ne he fun he => hne (Fin.ext he))) _
  obtain ⟨P,hP⟩ := h _ _ p (by rwa [Fintype.card_fin]) (Fintype.card_fin _)
  have hc (b) : x.cost b = 1 + b.val := by
    change (voters (Fin n)).E (fun _ => dist (0:ℝ) (z b)) = _
    rw [Lot.const,hg]
  have hh := on_real hP x hs ⟨0,hm⟩
  have hl : (1:ℝ) ≤ P.E x.cost := P.ge fun b => by rw [hc]; simp
  simpa [hc] using hl.trans hh

/-- Restricting the realizations cannot increase the optimum. -/
theorem value_le_weak (hn : 0 < n) (hm : 0 < m) (ht : T n) : value Y T m ≤ weakValue Y T m :=
  le_csInf ⟨3,three⟩ fun _ h =>
    csInf_le ⟨1,fun _ g => one hn hm g ht⟩ (weak_bound h)

theorem weakValue_le (hn : 0 < n) (hm : 0 < m) (ht : T n) (h : weak Y T m D) :
    weakValue Y T m ≤ D := csInf_le ⟨1,fun _ g => one hn hm (weak_bound g) ht⟩ h

theorem weak_le_met (hn : 0 < n) (hm : 0 < m) (ht : T n) : weakValue Y T m ≤ Exact.dm T m :=
  Exact.le_dm fun _ h => weakValue_le hn hm ht (weak_from_met h)

end Fixed
end Voting
