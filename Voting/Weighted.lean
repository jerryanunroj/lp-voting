import Voting.Conditional
import Voting.Binary
import Voting.Hereditary

/-! Sections 2.3 and 4.3 for voters of any weights: the support inequalities, the
first-place budget, the proportional-to-squares lottery, restrictions to fewer
candidates, and the removal of voters of weight zero. -/
noncomputable section
open scoped Classical
open Finset
namespace Voting
variable {V U B C X : Type}

namespace Profile

/-- The profile restricted to (a copy `B` of) some of the candidates. -/
def pull (p : Profile V C) (f : B → C) (hf : Function.Injective f) : Profile V B where
  rank v b := p.rank v (f b)
  inj v _ _ h := hf (p.inj v h)

/-- The profile in which voter `v` has the ballot of voter `g v`. -/
def assign (p : Profile U C) (g : V → U) : Profile V C where
  rank v := p.rank (g v)
  inj v := p.inj (g v)

/-- Candidate `b` is ranked first by voter `v`. -/
def fav (p : Profile V C) (v : V) (b : C) := ∀ c, p.pref v b c

theorem fav_unique {p : Profile V C} {v : V} {b c : C} (h : p.fav v b) (h' : p.fav v c) :
    b = c := p.anti (h c) (h' b)

theorem exists_fav [Fintype C] [Nonempty C] (p : Profile V C) (v : V) : ∃ b, p.fav v b := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ (p.rank v) univ_nonempty
  exact ⟨a,fun b => ha b (mem_univ _)⟩

theorem exists_last [Fintype C] [Nonempty C] (p : Profile V C) (v : V) :
    ∃ b, ∀ c, p.pref v c b := by
  obtain ⟨a,_,ha⟩ := exists_max_image univ (p.rank v) univ_nonempty
  exact ⟨a,fun b => ha b (mem_univ _)⟩

end Profile

namespace Scene
variable [MetricSpace X]

/-- The same locations for another profile whose comparisons all hold in `p`. -/
def reorder {p q : Profile V C} (x : Scene p X)
    (h : ∀ v b c, q.pref v b c → p.pref v b c) : Scene q X where
  v := x.v
  z := x.z
  comp v b c hq := x.comp v b c (h v b c hq)

def pull {p : Profile V C} (x : Scene p X) (f : B → C) (hf : Function.Injective f) :
    Scene (p.pull f hf) X where
  v := x.v
  z b := x.z (f b)
  comp v _ _ h := x.comp v _ _ h

def assign {p : Profile U C} (x : Scene p X) (g : V → U) : Scene (p.assign g) X where
  v i := x.v (g i)
  z := x.z
  comp i _ _ h := x.comp (g i) _ _ h

variable [Fintype V] [Fintype U] {p : Profile V C} {W : Lot V} (x : Scene p X)

theorem costBy_nn (a : C) : 0 ≤ x.costBy W a := W.ge fun _ => dist_nonneg

theorem assign_cost {q : Profile U C} (y : Scene q X) (g : V → U) (a : C) :
    (y.assign g).costBy W a = y.costBy (W.push g) a :=
  (W.push_E g fun u => dist (y.v u) (y.z a)).symm

/-- Equation (support), for voters of any weights. The first bound counts only the
costs of the voters in `A`. -/
theorem supportBy {a b : C} {A : V → Prop} (h : ∀ i, A i → p.pref i b a) :
    W.law A * dist (x.z a) (x.z b) ≤ 2 * W.E (fun i => bit (A i) * dist (x.v i) (x.z a)) ∧
    x.costBy W b - x.costBy W a ≤ (1 - W.law A) * dist (x.z a) (x.z b) := by
  constructor
  · rw [Lot.prob,← Lot.mul',← Lot.mul]
    apply Lot.mono
    intro i
    by_cases hi : A i
    · rw [bit_of hi]
      linarith [x.comp i _ _ (h i hi),dist_triangle (x.z a) (x.v i) (x.z b),
        dist_comm (x.z a) (x.v i)]
    · simp [hi]
  · have hx (i) : dist (x.v i) (x.z b) - dist (x.v i) (x.z a) ≤
        (1-bit (A i)) * dist (x.z a) (x.z b) := by
      by_cases hi : A i
      · rw [bit_of hi]; linarith [x.comp i _ _ (h i hi)]
      · rw [bit_not hi]; linarith [dist_triangle (x.v i) (x.z a) (x.z b)]
    have he := W.mono hx
    rw [Lot.sub,Lot.mul',Lot.sub,Lot.const] at he
    exact he

/-- Equation (path), for voters of any weights. -/
theorem pathBy {a b : C} {r : ℝ} (hr : 0 < r) (hp : r ≤ W.law fun i => p.pref i b a) :
    r * dist (x.z a) (x.z b) ≤ 2 * x.costBy W a ∧
    x.costBy W b ≤ (2/r-1) * x.costBy W a := by
  obtain ⟨h₁,h₂⟩ := x.supportBy (W := W) (A := fun i => p.pref i b a) (fun _ h => h)
  have hl : W.E (fun i => bit (p.pref i b a) * dist (x.v i) (x.z a)) ≤ x.costBy W a :=
    W.mono fun i => mul_le_of_le_one_left dist_nonneg (bit_le _)
  have hc : r * dist (x.z a) (x.z b) ≤ 2 * x.costBy W a := by
    linarith [mul_le_mul_of_nonneg_right hp (dist_nonneg (x := x.z a) (y := x.z b))]
  refine ⟨hc,?_⟩
  have hu : r ≤ 1 := hp.trans (W.law.le_one _)
  have hh := h₂.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hp 1) dist_nonneg)
  rw [sub_mul,one_mul,← mul_div_right_comm,le_sub_iff_add_le,le_div_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_right hh hr.le,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu)]

end Scene

section Budget
variable [Fintype V] [Fintype C] {W : Lot V} {p : Profile V C} {P : Lot C}

/-- The share of voters who rank `b` first. -/
def Profile.firstShare (p : Profile V C) (W : Lot V) (b : C) := W.law fun v => p.fav v b

/-- Equation (budget): first-place votes alone certify a guarantee. -/
theorem first_budget {L : ℝ} (hL : 1 ≤ L)
    (h : ∀ b, 2 * (1 - p.firstShare W b) * P.w b ≤ (L-1) * p.firstShare W b) :
    GeneralBy W L p P := by
  intro X _ x a
  let F (b : C) := W.E fun v => bit (p.fav v b) * dist (x.v v) (x.z a)
  have hb (b) : P.w b * (x.costBy W b - x.costBy W a) ≤ (L-1) * F b := by
    obtain ⟨h₁,h₂⟩ := x.supportBy (W := W) (a := a) (b := b) (A := fun v => p.fav v b)
      fun v hv => hv a
    change p.firstShare W b * _ ≤ 2 * F b at h₁
    change _ ≤ (1 - p.firstShare W b) * _ at h₂
    linarith [mul_le_mul_of_nonneg_left h₂ (P.nn b),
      mul_le_mul_of_nonneg_right (h b) (dist_nonneg (x := x.z a) (y := x.z b)),
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hL)]
  have hs : ∑ b, F b ≤ x.costBy W a := by
    unfold F
    rw [← W.sum]
    apply W.mono
    intro v
    rw [← sum_mul]
    refine mul_le_of_le_one_left dist_nonneg ?_
    by_cases hv : ∃ b, p.fav v b
    · obtain ⟨b,hb⟩ := hv
      rw [sum_eq_single b (fun c _ hc => bit_not fun h => hc (p.fav_unique h hb)) (by simp)]
      exact bit_le _
    · rw [sum_eq_zero fun b _ => bit_not fun h => hv ⟨b,h⟩]
      exact zero_le_one
  have he := sum_le_sum fun b (_ : b ∈ univ) => hb b
  rw [← mul_sum] at he
  have hh : ∑ b, P.w b * (x.costBy W b - x.costBy W a) = P.E (x.costBy W) - x.costBy W a := by
    change P.E (fun b => x.costBy W b - x.costBy W a) = _
    rw [Lot.sub,Lot.const]
  linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hL)]

namespace Weighted

/-- The distortion of the proportional-to-squares lottery for the split `s`. -/
def split (s : ℝ) := 1 / (s^2 + (1-s)^2)

theorem split_one {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : 1 ≤ split s := by
  rw [split,le_div_iff₀ (denom_pos _)]
  linarith [mul_nonneg hs (sub_nonneg.mpr hs')]
theorem split_two (s : ℝ) : split s ≤ 2 :=
  (div_le_iff₀ (denom_pos _)).mpr (by linarith [sq_nonneg (2*s-1)])
theorem split_grid {n a : ℕ} {s : ℝ} (hn : 0 < n) (he : s*n = (a:ℝ)) : split s ≤ binary n :=
  (div_le_iff₀ (denom_pos _)).mpr (binary_grid hn he)
theorem split_flip (s : ℝ) : split (1-s) = split s := by
  rw [split,split,sub_sub_cancel,add_comm]
theorem star_exact (s : ℝ) : 2*(1-s)*star s = (split s-1)*s := by
  unfold star split
  have h := (denom_pos s).ne'
  field_simp
  ring

end Weighted
open Weighted

/-- Equation (squares) for a lottery on two candidates who receive all first-place votes. -/
theorem two_favoritesBy {a c : C} (hac : a ≠ c)
    (h : ∀ v, 0 < W.w v → p.fav v a ∨ p.fav v c) :
    ∃ P : Lot C, GeneralBy W (split (p.firstShare W a)) p P := by
  let s := p.firstShare W a
  have hc : p.firstShare W c = 1 - s := by
    unfold s Profile.firstShare
    rw [← Law.compl,Lot.prob,Lot.prob]
    refine sum_congr rfl fun v _ => ?_
    rcases (W.nn v).eq_or_lt with h0|hv
    · rw [← h0,zero_mul,zero_mul]
    · exact congrArg (fun A : Prop => W.w v * bit A)
        (propext ⟨fun h₁ h₂ => hac (p.fav_unique h₂ h₁),(h v hv).resolve_left⟩)
  have h0 : 0 ≤ s := W.law.nonneg _
  have h1 : s ≤ 1 := W.law.le_one _
  refine ⟨(Lot.point c).mix (Lot.point a) (star s) (star_nn _) (star_le _),
    first_budget (split_one h0 h1) fun b => ?_⟩
  change 2*(1-p.firstShare W b)*((1-star s)*bit (c=b) + star s*bit (a=b)) ≤
    (split s-1)*p.firstShare W b
  by_cases ha : a = b
  · subst ha
    rw [bit_of rfl,bit_not hac.symm]
    linarith [star_exact s,show p.firstShare W a = s from rfl]
  · by_cases hb : c = b
    · subst hb
      have := star_exact (1-s)
      rw [star_flip,split_flip] at this
      rw [bit_of rfl,bit_not hac,hc]
      linarith
    · rw [bit_not ha,bit_not hb]
      have : 0 ≤ p.firstShare W b := W.law.nonneg _
      nlinarith [split_one h0 h1]

end Budget

section Restrict
variable [Fintype V] {W : Lot V} {p : Profile V C} {D H : ℝ}

/-- Every restriction to a nonempty set of candidates has a lottery that guarantees `D`
in general metric spaces, for voters of weights `W`. -/
def HereditaryBy (W : Lot V) (D : ℝ) (p : Profile V C) : Prop :=
  ∀ (B : Type) [Fintype B] [Nonempty B] (r : Profile V B) (f : B → C),
    Function.Injective f → (∀ i b, r.rank i b = p.rank i (f b)) → ∃ P, GeneralBy W D r P

theorem hereditaryBy_voters [Nonempty V] : HereditaryBy (voters V) D p ↔ Hereditary D p := Iff.rfl

theorem GeneralBy.mono [Fintype C] {P : Lot C} (h : GeneralBy W D p P) (hd : D ≤ H) :
    GeneralBy W H p P :=
  fun X _ x a => (h X x a).trans (mul_le_mul_of_nonneg_right hd (x.costBy_nn a))

theorem AcrossBy.mono [Fintype C] {I : Set ℝ} {P : Lot C} (h : AcrossBy W I D p P)
    (hd : D ≤ H) : AcrossBy W I H p P :=
  fun s hs d x a => (h s hs d x a).trans (mul_le_mul_of_nonneg_right hd (x.costBy_nn a))

theorem GeneralBy.across [Fintype C] {P : Lot C} (h : GeneralBy W D p P) (I : Set ℝ) :
    AcrossBy W I D p P := fun _ _ _ x a => h _ x a

/-- A guarantee depends only on the pairwise comparisons, not on the numbers in `rank`. -/
theorem GeneralBy.transport [Fintype C] {q : Profile V C} {P : Lot C} (h : GeneralBy W D p P)
    (hpq : ∀ v b c, p.pref v b c → q.pref v b c) : GeneralBy W D q P :=
  fun X _ x a => h X (x.reorder hpq) a

theorem AcrossBy.transport [Fintype C] {I : Set ℝ} {q : Profile V C} {P : Lot C}
    (h : AcrossBy W I D p P) (hpq : ∀ v b c, p.pref v b c → q.pref v b c) :
    AcrossBy W I D q P :=
  fun s hs d x a => h s hs d (x.reorder hpq) a

theorem HereditaryBy.mono (h : HereditaryBy W D p) (hd : D ≤ H) : HereditaryBy W H p := by
  intro B _ _ r f hf hr
  obtain ⟨P,hP⟩ := h B r f hf hr
  exact ⟨P,hP.mono hd⟩

theorem HereditaryBy.pull (h : HereditaryBy W D p) (f : B → C) (hf : Function.Injective f) :
    HereditaryBy W D (p.pull f hf) :=
  fun A _ _ r g hg hr => h A r (f ∘ g) (hf.comp hg) hr

theorem HereditaryBy.self [Fintype C] [Nonempty C] (h : HereditaryBy W D p) :
    ∃ P, GeneralBy W D p P := h C p id Function.injective_id fun _ _ => rfl

end Restrict

/-! Voters of weight zero can be dropped, or placed anywhere. -/

/-- The voters of positive weight. -/
abbrev Lot.Active [Fintype V] (W : Lot V) := {v // 0 < W.w v}

theorem Lot.sum_active [Fintype V] (W : Lot V) (f : V → ℝ) :
    ∑ v : W.Active, W.w v * f v = W.E f := by
  rw [← Finset.sum_subtype (univ.filter fun v => 0 < W.w v) (by simp) fun v => W.w v * f v]
  refine sum_subset (subset_univ _) fun v _ hv => ?_
  have h0 : W.w v = 0 := le_antisymm (by simpa using hv) (W.nn v)
  rw [h0,zero_mul]

/-- The lottery `W` on the voters of positive weight. -/
def Lot.onActive [Fintype V] (W : Lot V) : Lot W.Active where
  w v := W.w v
  nn v := W.nn v
  total := by simpa using W.sum_active fun _ => 1

theorem Lot.onActive_E [Fintype V] (W : Lot V) (f : V → ℝ) :
    W.onActive.E (fun v => f v) = W.E f := W.sum_active f

/-- The profile of the voters of positive weight. -/
abbrev Profile.active [Fintype V] (p : Profile V C) (W : Lot V) : Profile W.Active C :=
  p.assign Subtype.val

section Active
variable [Fintype V] [Fintype C] {W : Lot V} {p : Profile V C} {D : ℝ} {P : Lot C}

theorem AcrossBy.of_active {I : Set ℝ} (h : AcrossBy W.onActive I D (p.active W) P) :
    AcrossBy W I D p P := by
  intro s hs d x a
  have he : (x.assign (Subtype.val : W.Active → V)).costBy W.onActive = x.costBy W :=
    funext fun b => W.onActive_E fun v => dist (x.v v) (x.z b)
  have := h s hs d (x.assign Subtype.val) a
  rwa [he] at this

theorem GeneralBy.of_active (h : GeneralBy W.onActive D (p.active W) P) : GeneralBy W D p P := by
  intro X _ x a
  have he : (x.assign (Subtype.val : W.Active → V)).costBy W.onActive = x.costBy W :=
    funext fun b => W.onActive_E fun v => dist (x.v v) (x.z b)
  have := h X (x.assign Subtype.val) a
  rwa [he] at this

/-- Voters of weight zero do not affect a metric guarantee: they can be placed at a
large common distance from all candidates. -/
theorem GeneralBy.active (h : GeneralBy W D p P) : GeneralBy W.onActive D (p.active W) P := by
  intro X _ x a
  let _ : Nonempty V := W.nonempty
  let _ : Nonempty C := ⟨a⟩
  let R := ∑ v, ∑ c, dist (x.v v) (x.z c)
  have hR (v c) : dist (x.v v) (x.z c) ≤ R :=
    (single_le_sum (f := fun c => dist (x.v v) (x.z c)) (fun _ _ => dist_nonneg)
      (mem_univ c)).trans (single_le_sum (f := fun v => ∑ c, dist (x.v v) (x.z c))
        (fun _ _ => sum_nonneg fun _ _ => dist_nonneg) (mem_univ v))
  have h0 : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => dist_nonneg
  let f (v : V) (c : C) := if hv : 0 < W.w v then dist (x.v ⟨v,hv⟩) (x.z c) else R
  have hf (v c) : 0 ≤ f v c := by unfold f; split <;> positivity
  have hfR (v c) : f v c ≤ R := by unfold f; split; exacts [hR _ _,le_rfl]
  obtain ⟨Y,_,y,hy⟩ := Paths.realization (p := p) hf (fun i a j b => by
    by_cases hi : 0 < W.w i
    · by_cases hj : 0 < W.w j
      · simp only [f,dite_eq_left hi,dite_eq_left hj]
        linarith [dist_triangle4 (x.v ⟨i,hi⟩) (x.z a) (x.v ⟨j,hj⟩) (x.z b),
          dist_comm (x.z a) (x.v ⟨j,hj⟩)]
      · have : f j b = R := dite_eq_right hj
        linarith [hf i a,hf j a,hfR i b]
    · have : f i a = R := dite_eq_right hi
      linarith [hf j a,hf j b,hfR i b]) (fun v b c hv => by
    by_cases hi : 0 < W.w v
    · simp only [f,dite_eq_left hi]
      exact x.comp ⟨v,hi⟩ b c hv
    · simp only [f,dite_eq_right hi,le_refl])
  have he : y.costBy W = x.costBy W.onActive := by
    funext b
    change W.E _ = _
    rw [← W.onActive_E]
    refine Lot.congr _ fun v => ?_
    rw [hy]
    exact dite_eq_left v.property
  rw [← he]
  exact h Y y a

omit [Fintype C] in
theorem HereditaryBy.active (h : HereditaryBy W D p) :
    HereditaryBy W.onActive D (p.active W) := by
  intro B _ _ r f hf hr
  obtain ⟨P,hP⟩ := h B (p.pull f hf) f hf fun _ _ => rfl
  refine ⟨P,?_⟩
  have he : r = (p.pull f hf).active W := by
    cases r
    congr
    funext i b
    exact hr i b
  rw [he]
  exact hP.active

end Active

/-- One location per ballot. If voter `v` has the ballot of `g v`, some choice of one voter
for each ballot of positive weight is at least as bad for the lottery `P`. -/
theorem Scene.exists_worst [Fintype V] [Fintype U] [Fintype C] [MetricSpace X]
    {p : Profile V C} {q : Profile U C} (x : Scene p X) (W : Lot V) (g : V → U)
    (hg : ∀ v b c, q.pref (g v) b c → p.pref v b c) (P : Lot C) (D : ℝ) (a : C) :
    ∃ y : Scene (q.active (W.push g)) X, y.z = x.z ∧
      P.E (x.costBy W) - D * x.costBy W a ≤
        P.E (y.costBy (W.push g).onActive) - D * y.costBy (W.push g).onActive a := by
  let F (v : V) := P.E (fun b => dist (x.v v) (x.z b)) - D * dist (x.v v) (x.z a)
  have hex (u : (W.push g).Active) : ∃ v, g v = u ∧ ∀ i, g i = u → F i ≤ F v := by
    obtain ⟨v,hv⟩ := W.law.exists_of_pos (A := fun v => g v = u) u.property
    obtain ⟨i,hi,hm⟩ := exists_max_image (univ.filter fun v => g v = u) F ⟨v,by simp [hv]⟩
    exact ⟨i,(mem_filter.mp hi).2,fun j hj => hm j (by simp [hj])⟩
  choose k hk hm using hex
  refine ⟨⟨fun u => x.v (k u),x.z,fun u b c h => x.comp _ b c (hg _ b c (by rwa [hk]))⟩,rfl,?_⟩
  have e₁ : P.E (x.costBy W) - D * x.costBy W a = W.E F := by
    unfold F Scene.costBy
    rw [Lot.sub,Lot.mul,Lot.swap]
  have e₂ (y : Scene (q.active (W.push g)) X) (hy : y.z = x.z) (hv : ∀ u, y.v u = x.v (k u)) :
      P.E (y.costBy (W.push g).onActive) - D * y.costBy (W.push g).onActive a =
        (W.push g).onActive.E fun u => F (k u) := by
    unfold F Scene.costBy
    rw [Lot.sub,Lot.mul,Lot.swap]
    simp only [hy,hv]
  rw [e₁,e₂ _ rfl fun _ => rfl]
  let G (u : U) := if hu : 0 < (W.push g).w u then F (k ⟨u,hu⟩) else 0
  have e₃ : (W.push g).onActive.E (fun u => F (k u)) = W.E fun v => G (g v) := by
    rw [← W.push_E g G,← (W.push g).onActive_E]
    exact Lot.congr _ fun u => (show G u = F (k u) from dite_eq_left u.property).symm
  rw [e₃]
  refine sum_le_sum fun v _ => ?_
  rcases (W.nn v).eq_or_lt with h0|hv
  · rw [← h0,zero_mul,zero_mul]
  · have hu : 0 < (W.push g).w (g v) := by
      change 0 < ∑ i, W.w i * bit (g i = g v)
      exact sum_pos' (fun i _ => mul_nonneg (W.nn i) (bit_nn _)) ⟨v,mem_univ _,by simpa using hv⟩
    refine mul_le_mul_of_nonneg_left ?_ hv.le
    change _ ≤ dite _ _ _
    rw [dite_eq_left hu]
    exact hm ⟨g v,hu⟩ v rfl

end Voting
