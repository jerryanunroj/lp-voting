import Voting.Limit
import Voting.Measurability

/-! Section 5.2. The first majority bound. -/
noncomputable section
open MeasureTheory
namespace Voting

/-- The count in the proof of Proposition 2(a). -/
theorem RayLimit.first (l : RayLimit) (hL : 0 < l.L) {j : l.E} (hj : j ≠ 0) :
    l.L * l.μ.real {ω | ‖l.v ω - j‖ ≤ ‖l.v ω‖} ≤
      (1 + l.L) * (1 - l.μ.real {ω | ‖l.v ω - j‖ ≤ ‖l.v ω‖}) := by
  set B : Set l.Ω := {ω | ‖l.v ω - j‖ ≤ ‖l.v ω‖}
  have hB : MeasurableSet B := l.hv (measurableSet_supports l.meas j)
  have h0 : ∀ ω ∈ B, l.v ω ∈ cone j := fun ω h => Supports.mem_cone h
  have hne : ∀ ω ∈ B, l.v ω ≠ 0 := fun ω h e => zero_notMem_cone hj (e ▸ h0 ω h)
  have opp : ∀ ω ∈ B, ∀ t : ℝ, 0 ≤ t → -(t • l.v ω) ∉ cone j := by
    intro ω h t ht
    rcases ht.eq_or_lt with rfl | ht
    · simpa using zero_notMem_cone hj
    · exact neg_notMem_cone hj (cone_smul (h0 ω h) ht)
  have hC : l.μ.real B ≤ l.μ.real (l.C ⁻¹' cone j) := by
    refine real_mono_ae ?_
    filter_upwards [l.rays] with ω h hω
    obtain ⟨t, ht, e⟩ := (h (hne ω hω)).1
    exact Set.mem_preimage.2 (e ▸ cone_smul (h0 ω hω) ht)
  have hS : l.μ.real (l.S ⁻¹' cone j) ≤ l.μ.real Bᶜ := by
    refine real_mono_ae ?_
    filter_upwards [l.rays] with ω h hω hb
    obtain ⟨t, ht, e⟩ := (h (hne ω hb)).2.1
    exact opp ω hb t ht (e ▸ hω)
  have hF : l.μ.real (l.F ⁻¹' cone j) ≤ l.μ.real Bᶜ := by
    refine real_mono_ae ?_
    filter_upwards [l.rays] with ω h hω hb
    obtain ⟨t, ht, e⟩ := (h (hne ω hb)).2.2
    exact opp ω hb t ht (e ▸ hω)
  have hc := l.conserve _ (measurableSet_cone l.meas hj) (zero_notMem_cone hj)
  rw [probReal_compl_eq_one_sub hB] at hS hF
  nlinarith [mul_le_mul_of_nonneg_left hC hL.le, mul_le_mul_of_nonneg_left hF hL.le]

end Voting
