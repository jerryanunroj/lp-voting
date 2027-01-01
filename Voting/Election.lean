import Voting.Kernel
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Section 3.4. Sequences of elections in `ℓ_s^d`. The sets, the dimension and
the exponent may change along the sequence. Distances are divided by the
comparator cost. -/
noncomputable section
open Filter Topology
namespace Voting

/-- A profile, a realization in `ℓ_s^d`, and a lottery with a metric guarantee `D`. -/
structure Election where
  V : Type
  C : Type
  [vf : Fintype V]
  [vn : Nonempty V]
  [cf : Fintype C]
  [cn : Nonempty C]
  p : Profile V C
  s : ℝ
  d : ℕ
  x : Scene p (Space s d)
  P : Lot C
  D : ℝ
  metric : General D p P

attribute [instance] Election.vf Election.vn Election.cf Election.cn

namespace Election
/-- A sequence of candidates, one from each election. -/
abbrev Comparators (e : ℕ → Election) := ∀ k, (e k).C
variable {e : ℕ → Election} {a b : Comparators e} {L q : ℝ}

/-- `d(a,b)/SC(a)`. -/
def radius (e : ℕ → Election) (a b : Comparators e) (k : ℕ) :=
  dist ((e k).x.z (a k)) ((e k).x.z (b k)) / (e k).x.cost (a k)
/-- The share of voters who rank `b` above `a`. -/
def share (e : ℕ → Election) (a b : Comparators e) (k : ℕ) :=
  (voters (e k).V).law fun v => ¬ (e k).p.pref v (a k) (b k)
def ratio (e : ℕ → Election) (a : Comparators e) (k : ℕ) :=
  (e k).P.E (e k).x.cost / (e k).x.cost (a k)

/-- Equation (tight) at `D = 1 + 2L`. The numbers `(e k).D` are guarantees in all metric
spaces, and they tend to `D`. -/
structure Tight (e : ℕ → Election) (a : Comparators e) (L : ℝ) : Prop where
  cost : ∀ᶠ k in atTop, 0 < (e k).x.cost (a k)
  bound : Tendsto (fun k => (e k).D) atTop (𝓝 (1+2*L))
  tight : Tendsto (ratio e a) atTop (𝓝 (1+2*L))

/-- The distance from `a` to `b`, relative to the cost of `a`, is bounded away from zero. -/
def Apart (e : ℕ → Election) (a b : Comparators e) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ radius e a b k

theorem Tight.subseq (h : Tight e a L) {ψ : ℕ → ℕ} (hs : StrictMono ψ) :
    Tight (e ∘ ψ) (fun n => a (ψ n)) L :=
  ⟨hs.tendsto_atTop.eventually h.cost,h.bound.comp hs.tendsto_atTop,
   h.tight.comp hs.tendsto_atTop⟩

end Election

/-- Voter `v` objects to the committee `K` in favor of `a` if she prefers `a` to every
member of `K`. -/
def Profile.Objects {V C : Type} (p : Profile V C) (K : Finset C) (a : C) (v : V) : Prop :=
  ∀ c ∈ K, ¬ p.pref v c a

end Voting
