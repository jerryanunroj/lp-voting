import Voting.Binary
import Voting.Hereditary

/-! Section 2.3. The squared support probabilities work against every comparator as
soon as two favorites cover the voters, including empty or coincident blocs. -/
noncomputable section
namespace Voting
namespace Two
variable {V C X : Type} [Fintype V] [Nonempty V] {p : Profile V C}

def Favorite (p : Profile V C) (A : V → Prop) (a : C) :=
  ∀ i, A i → ∀ c, p.pref i a c

def factor (p : ℝ) := 1/(p^2+(1-p)^2)

theorem factor_flip (p : ℝ) : factor (1-p) = factor p := by
  rw [factor,factor,sub_sub_cancel,add_comm]

theorem factor_one {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) : 1 ≤ factor p := by
  rw [factor,le_div_iff₀ (denom_pos _)]
  linarith [mul_nonneg hp (sub_nonneg.mpr hq)]

theorem star_exact (p : ℝ) : 2*(1-p)*star p = (factor p-1)*p := by
  unfold star factor
  have h := (denom_pos p).ne'
  field_simp
  ring

theorem factor_grid {n a : ℕ} {p : ℝ} (hn : 0 < n) (he : p*n = (a:ℝ)) :
    factor p ≤ binary n := (div_le_iff₀ (denom_pos _)).mpr (binary_grid hn he)

theorem part [MetricSpace X] (x : Scene p X) (c : C) {A : V → Prop} {a : C}
    (h : Favorite p A a) :
    star ((voters V).law A)*(x.cost a - x.cost c) ≤
      (factor ((voters V).law A)-1)*(voters V).E (fun v =>
        bit (A v) * dist (x.v v) (x.z c)) := by
  obtain ⟨hl,hu⟩ := x.support (A := A) (a := c) (b := a) fun v hv => h v hv c
  have hb := sub_nonneg.mpr (factor_one ((voters V).law.nonneg A) ((voters V).law.le_one A))
  linarith only [mul_le_mul_of_nonneg_left hu (star_nn ((voters V).law A)),
    congrArg (fun y => y * dist (x.z c) (x.z a)) (star_exact ((voters V).law A)),
    mul_le_mul_of_nonneg_left hl hb]

/-- With two favorites, the binary split factor holds against all
comparators, even candidates who never come first. -/
theorem two_favorites [Fintype C] {A : V → Prop} {a b : C}
    (ha : Favorite p A a) (hb : Favorite p (fun v => ¬ A v) b) :
    General (factor ((voters V).law A)) p
      ((Lot.point b).mix (Lot.point a) (star ((voters V).law A)) (star_nn _) (star_le _)) := by
  intro X _ x c
  have hA := part x c ha
  have hB := part x c hb
  rw [Law.compl,star_flip,factor_flip] at hB
  let F v := bit (A v) * dist (x.v v) (x.z c)
  let G v := bit (¬ A v) * dist (x.v v) (x.z c)
  have he : (voters V).E F + (voters V).E G = x.cost c := by
    rw [← Lot.add]
    apply Lot.congr
    intro i
    simp only [F,G,bit_comp]
    ring
  rw [Lot.mix_E,Lot.point_E,Lot.point_E]
  unfold F G at he
  linarith [congrArg (fun a : ℝ => (factor ((voters V).law A)-1)*a) he]

theorem guarantee [Fintype C] {A : V → Prop} {a b : C}
    (ha : Favorite p A a) (hb : Favorite p (fun v => ¬ A v) b) :
    ∃ P : Lot C, General (binary (Fintype.card V)) p P := by
  obtain ⟨i,_,hi⟩ := voters_grid A
  exact ⟨_, fun X _ x c => (two_favorites ha hb X x c).trans
    (mul_le_mul_of_nonneg_right (factor_grid Fintype.card_pos hi) (x.nn c))⟩

omit [Nonempty V] in
theorem common [Fintype C] [Nonempty C] (p : Profile V C) (A : V → Prop)
    (h : ∀ i j, A i → A j → p.rank i = p.rank j) : ∃ a, Favorite p A a := by
  by_cases hv : ∃ i, A i
  · obtain ⟨i,hi⟩ := hv
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (p.rank i) Finset.univ_nonempty
    refine ⟨a,fun v h' c => ?_⟩
    unfold Profile.pref
    rw [h v i h' hi]
    exact ha c (Finset.mem_univ _)
  · exact ⟨Classical.arbitrary C,fun v h' => (hv ⟨v,h'⟩).elim⟩

theorem hereditary (p : Profile V C) (A : V → Prop)
    (h : ∀ i j, (A i ↔ A j) → p.rank i = p.rank j) :
    Hereditary (binary (Fintype.card V)) p := by
  intro B _ _ r f _ hr
  have he (i j) (hi : A i ↔ A j) : r.rank i = r.rank j := by
    ext b
    rw [hr,hr,h i j hi]
  obtain ⟨a,ha⟩ := common r A (fun i j hi hj => he i j (iff_of_true hi hj))
  obtain ⟨b,hb⟩ := common r (fun i => ¬A i)
    (fun i j hi hj => he i j (iff_of_false hi hj))
  exact guarantee ha hb

end Two
end Voting
