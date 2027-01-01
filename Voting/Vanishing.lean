import Mathlib.Analysis.SpecificLimits.Basic

/-! A fixed positive sequence tending to zero. -/
noncomputable section
open Filter Topology
namespace Voting
def eta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem eta_pos (n : ℕ) : 0 < eta n := by unfold eta; positivity
theorem eta_zero : Tendsto eta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
end Voting
