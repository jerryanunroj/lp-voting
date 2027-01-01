import Voting.Lot
import Voting.LpSpace

/-! The voting problem. All actors and labels are finite, codomains of realizations
are allowed to vary for a fixed profile. In particular the lottery does not know
the metric, the positions, the exponent, the dimension, or the comparator. The voters of a
profile have equal weights. Section 4.3 also uses weighted voters, which are
described by a lottery `W` on the set of voters. -/
noncomputable section
namespace Voting

structure Profile (V C : Type) where
  rank : V → C → ℕ
  inj : ∀ v, Function.Injective (rank v)

variable {V C X : Type}

namespace Profile
variable (p : Profile V C)
def pref (v : V) (i j : C) := p.rank v i ≤ p.rank v j

@[simp] theorem self (v : V) (b : C) : p.pref v b b := le_rfl
theorem trans {v : V} {i j k : C} (h : p.pref v i j) (h' : p.pref v j k) :
    p.pref v i k := le_trans h h'
theorem total (v : V) (i j : C) : p.pref v i j ∨ p.pref v j i := le_total _ _
theorem anti {v : V} {i j : C} (h : p.pref v i j) (h' : p.pref v j i) : i = j :=
  p.inj v (le_antisymm h h')
theorem flip {i j : C} (hne : i ≠ j) (v : V) : (¬p.pref v i j) ↔ p.pref v j i :=
  ⟨fun hn => (p.total _ _ _).resolve_left hn,fun h h' => hne (p.anti h' h)⟩

variable [Fintype V] [Nonempty V]
def share (i j : C) := (voters V).law fun v => p.pref v i j
def balanced (q : ℝ) : Prop := ∀ i j, i ≠ j → q ≤ p.share i j
theorem share_flip {i j : C} (hne : i ≠ j) : p.share j i = 1 - p.share i j := by
  unfold share
  rw [← Law.compl]
  exact Law.eq _ fun v => (p.flip hne v).symm
theorem balanced_zero : p.balanced 0 := fun _ _ _ => (voters V).law.nonneg _
end Profile

structure Scene (p : Profile V C) (X : Type) [MetricSpace X] where
  v : V → X
  z : C → X
  comp : ∀ i b c, p.pref i b c → dist (v i) (z b) ≤ dist (v i) (z c)

variable [Fintype V] [Nonempty V]
namespace Scene
variable {p : Profile V C} [MetricSpace X] (x : Scene p X)

/-- The social cost: the mean distance of the voters to `a`. -/
def cost (a : C) := (voters V).E fun i => dist (x.v i) (x.z a)

/-- The social cost when voter `i` has the weight `W i`. -/
def costBy (W : Lot V) (x : Scene p X) (a : C) := W.E fun i => dist (x.v i) (x.z a)
theorem costBy_voters : x.costBy (voters V) = x.cost := rfl

theorem nn (a) : 0 ≤ x.cost a := (voters V).ge fun _ => dist_nonneg
theorem step (a b : C) : x.cost b ≤ x.cost a + dist (x.z a) (x.z b) := by
  have hh := (voters V).mono (fun i => dist_triangle (x.v i) (x.z a) (x.z b))
  rwa [Lot.add,Lot.const] at hh

theorem close (a b : C) : p.share b a * dist (x.z a) (x.z b) ≤ 2 * x.cost a := by
  rw [Profile.share,Lot.prob,← Lot.mul',cost,← Lot.mul]
  apply Lot.mono
  intro i
  by_cases h : p.pref i b a
  · rw [bit_of h,one_mul]
    linarith [x.comp i b a h,dist_triangle (x.z a) (x.v i) (x.z b),
      dist_comm (x.z a) (x.v i)]
  · rw [bit_not h,zero_mul]
    positivity

variable [Fintype C] [Nonempty C] in
theorem take_best : ∃ a, ∀ b, x.cost a ≤ x.cost b := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ x.cost Finset.univ_nonempty
  exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩

omit [Fintype V] [Nonempty V] in
theorem comp_rev (i : V) (a b : C)
    (h : dist (x.v i) (x.z a) < dist (x.v i) (x.z b)) : p.pref i a b :=
  (p.total i a b).resolve_right fun h' => h.not_ge (x.comp i b a h')

end Scene
variable [Fintype C]

/-- A fixed lottery's guarantee on all metrics consistent with a profile. -/
def General (D : ℝ) (p : Profile V C) (P : Lot C) :=
  ∀ (X : Type) [MetricSpace X] (x : Scene p X) (a : C), P.E x.cost ≤ D * x.cost a

/-- The analogous guarantee in `ℓ_s`, for a fixed exponent and every dimension. -/
def InLp (s D : ℝ) (p : Profile V C) (P : Lot C) :=
  ∀ (d : ℕ) (x : Scene p (Space s d)) (a : C), P.E x.cost ≤ D * x.cost a

/-- A guarantee in `ℓ_s` for all exponents `s` in a set `I` at once. -/
def Across (I : Set ℝ) (D : ℝ) (p : Profile V C) (P : Lot C) := ∀ s ∈ I, InLp s D p P

/-- The metric guarantee for voters of weights `W`. -/
def GeneralBy (W : Lot V) (D : ℝ) (p : Profile V C) (P : Lot C) :=
  ∀ (X : Type) [MetricSpace X] (x : Scene p X) (a : C), P.E (x.costBy W) ≤ D * x.costBy W a

/-- The guarantee in `ℓ_s` for all `s ∈ I` and voters of weights `W`. -/
def AcrossBy (W : Lot V) (I : Set ℝ) (D : ℝ) (p : Profile V C) (P : Lot C) :=
  ∀ s ∈ I, ∀ (d : ℕ) (x : Scene p (Space s d)) (a : C), P.E (x.costBy W) ≤ D * x.costBy W a

theorem generalBy_voters {D : ℝ} {p : Profile V C} {P : Lot C} :
    GeneralBy (voters V) D p P ↔ General D p P := Iff.rfl
theorem acrossBy_voters {I : Set ℝ} {D : ℝ} {p : Profile V C} {P : Lot C} :
    AcrossBy (voters V) I D p P ↔ Across I D p P := Iff.rfl

def MetricBound (D : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), ∃ P : Lot C, General D p P

def LpBound (s D : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (p : Profile V C), ∃ P : Lot C, InLp s D p P

/-- Optimal randomized ordinal distortion for arbitrary metrics. -/
def DMet : ℝ := sInf {D : ℝ | MetricBound D}
/-- Optimal randomized ordinal distortion for the `ℓ_s` norm, all dimensions. -/
def DLp (s : ℝ) : ℝ := sInf {D : ℝ | LpBound s D}

theorem General.inLp {D : ℝ} {p : Profile V C} {P : Lot C} (h : General D p P) (s : ℝ) :
    InLp s D p P := fun _ x a => h _ x a
theorem General.across {D : ℝ} {p : Profile V C} {P : Lot C} (h : General D p P) (I : Set ℝ) :
    Across I D p P := fun s _ => h.inLp s
theorem InLp.mono {s D H : ℝ} {p : Profile V C} {P : Lot C} (h : InLp s D p P) (hd : D ≤ H) :
    InLp s H p P := fun d x a => (h d x a).trans (mul_le_mul_of_nonneg_right hd (x.nn a))
theorem Across.mono {I : Set ℝ} {D H : ℝ} {p : Profile V C} {P : Lot C} (h : Across I D p P)
    (hd : D ≤ H) : Across I H p P := fun s hs => (h s hs).mono hd

theorem metric_three : MetricBound 3 := by
  intro V C _ _ _ _ p
  have first (i : V) : ∃ b, ∀ a, p.pref i b a := by
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (p.rank i) Finset.univ_nonempty
    exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩
  choose b hb using first
  refine ⟨(voters V).push b,?_⟩
  intro X _ x a
  rw [Lot.push_E]
  have aux (i : V) : x.cost (b i) ≤ x.cost a + 2 * dist (x.v i) (x.z a) := by
    linarith [x.comp i _ _ (hb i a),x.step a (b i),dist_triangle (x.z a) (x.v i) (x.z (b i)),
      dist_comm (x.z a) (x.v i)]
  apply ((voters V).mono aux).trans
  rw [Lot.add,Lot.const,Lot.mul]
  change x.cost a + 2*x.cost a ≤ 3*x.cost a
  linarith

end Voting
