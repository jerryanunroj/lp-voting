import Voting.CycleExampleProfile

/-! Section 2.2, the graph in Figure 1(a) of the paper. An edge joins voter 2 to each of
`A`, `B`, `C` and voter 3 to `A`, `C`. Voter 1 shares the vertex `A`. -/
noncomputable section
namespace Voting.Condorcet

/-- The five vertices of the graph. -/
inductive Node | A | B | C | second | third
deriving Fintype, DecidableEq

namespace Node

/-- Two vertices are joined by an edge. -/
def edge : Node → Node → Bool
  | second, A | second, B | second, C | third, A | third, C
  | A, second | B, second | C, second | A, third | C, third => true
  | _, _ => false

/-- Walks with a given number of edges. -/
inductive Walk : Node → Node → ℕ → Prop
  | stay (x : Node) : Walk x x 0
  | step {x y z n} : edge x y → Walk y z n → Walk x z (n+1)

/-- Distances measured in edges. Each edge has length one half. -/
def steps : Node → Node → ℕ
  | A, A | B, B | C, C | second, second | third, third => 0
  | B, third | third, B => 3
  | x, y => if edge x y then 1 else 2

theorem triangle (x y z : Node) : steps x z ≤ steps x y + steps y z := by
  revert x y z
  decide

theorem shortest (x z : Node) : IsLeast {n | Walk x z n} (steps x z) := by
  constructor
  · change Walk x z (steps x z)
    have aux (n : ℕ) (a : Node) (h : steps a z = n) : Walk a z n := by
      induction n generalizing a with
      | zero =>
        have he : ∀ i j, steps i j = 0 → i = j := by decide
        rw [he a z h]
        exact .stay _
      | succ n ih =>
        have next : ∀ i j, i ≠ j → ∃ b, edge i b = true ∧ steps b j + 1 = steps i j := by decide
        obtain ⟨b,hb,hb'⟩ := next a z (by rintro rfl; cases a <;> simp [steps] at h)
        exact .step hb (ih b (by omega))
    exact aux _ _ rfl
  · intro n h
    change Walk x z n at h
    induction h with
    | stay a => cases a <;> simp [steps]
    | @step a b c k h _ ih =>
      have one : ∀ i j, edge i j = true → steps i j = 1 := by decide
      have ht := triangle a b c
      rw [one a b h] at ht
      omega

instance : MetricSpace Node where
  dist x y := (steps x y:ℝ)/2
  dist_self x := by cases x <;> norm_num [steps]
  dist_comm x y := by rw [show steps x y = steps y x by revert x y; decide]
  dist_triangle x y z := by
    have h : (steps x z:ℝ) ≤ steps x y + (steps y z:ℝ) := by exact_mod_cast triangle x y z
    linarith
  eq_of_dist_eq_zero := by
    intro x y h
    have he : ∀ i j, steps i j = 0 → i = j := by decide
    apply he
    simpa using h

/-- The metric is the shortest-path distance with edges of length one half. -/
theorem graph_distance (x y : Node) :
    IsLeast {d : ℝ | ∃ n, Walk x y n ∧ d = (n:ℝ)/2} (dist x y) := by
  have hm := shortest x y
  refine ⟨⟨_,hm.1,rfl⟩,?_⟩
  rintro _ ⟨n,h,rfl⟩
  change (steps x y:ℝ) / 2 ≤ _
  gcongr
  exact hm.2 h

end Node

open Node

/-- The distances of the voters (rows) to the candidates (columns), as in the table. -/
def matrix : Label → Label → ℝ := ![![0,1,1],![1/2,1/2,1/2],![1/2,3/2,1/2]]
/-- The vertices of the voters. -/
def voterAt : Label → Node := ![A,second,third]
/-- The vertices of the candidates. -/
def candidateAt : Label → Node := ![A,B,C]

theorem dist_matrix (i a : Label) : dist (voterAt i) (candidateAt a) = matrix i a := by
  change (steps _ _:ℝ)/2 = _
  fin_cases i <;> fin_cases a <;> norm_num [voterAt,candidateAt,steps,edge,matrix]

/-- The realization in Figure 1(a). -/
def scene : Scene profile Node where
  v := voterAt
  z := candidateAt
  comp i a b h := by
    rw [dist_matrix,dist_matrix]
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [Profile.pref,profile,ranks,matrix] at *

/-- Voters 2 and 3 are distinct midpoints of `A` and `C`, at different distances from `B`. -/
theorem two_midpoints :
    scene.v 1 ≠ scene.v 2 ∧ dist (scene.z 0) (scene.z 2) = 1 ∧
    (∀ i : Label, i ≠ 0 → dist (scene.v i) (scene.z 0) = 1/2 ∧
      dist (scene.v i) (scene.z 2) = 1/2) ∧
    dist (scene.v 1) (scene.z 1) = 1/2 ∧ dist (scene.v 2) (scene.z 1) = 3/2 := by
  refine ⟨by decide,?_,?_,dist_matrix 1 1,dist_matrix 2 1⟩
  · change (steps A C:ℝ)/2 = 1
    norm_num [steps,edge]
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨dist_matrix 1 0,dist_matrix 1 2⟩
    · exact ⟨dist_matrix 2 0,dist_matrix 2 2⟩

end Voting.Condorcet
