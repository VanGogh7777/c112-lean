module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CXS6105f.DirichletCore

def smallBump (c : ℝ) (hc : 0 < c) (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (c / ((n : ℝ)+1)) / 2
  rOut := c / ((n : ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < c / ((n : ℝ)+1) := by positivity
    linarith

lemma smallBump_rOut_pos (c : ℝ) (hc : 0 < c) (n : ℕ) :
    0 < (smallBump c hc n).rOut := by simp only [smallBump]; positivity

lemma smallBump_rOut_le (c : ℝ) (hc : 0 < c) (n : ℕ) :
    (smallBump c hc n).rOut ≤ c := by
  change c / ((n : ℝ)+1) ≤ c
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma smallBump_rOut_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n => (smallBump c hc n).rOut) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  simpa only [smallBump, mul_zero, div_eq_mul_inv, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp hn).const_mul c

lemma smallBump_normed_zero_outside (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∀ x, x ∉ Icc (-(smallBump c hc n).rOut) (smallBump c hc n).rOut →
      (smallBump c hc n).normed volume x = 0 := by
  intro x hx
  apply Function.notMem_support.mp
  rw [ContDiffBump.support_normed_eq]
  intro hi
  apply hx
  have ha : |x| < (smallBump c hc n).rOut := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hi
  exact ⟨(abs_lt.mp ha).1.le, (abs_lt.mp ha).2.le⟩

end CXS6105f.DirichletCore
