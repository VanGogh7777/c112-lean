module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! C112 v0.6, §7 p. 7, with physical moments and the Pauli density convention
from §2.1–2.2 p. 2, immediately before Eq. (4), Eqs. (7)–(8) and the text before Eq. (10). -/

noncomputable section
open MeasureTheory Set FourierTransform InnerProductSpace
open scoped ENNReal ComplexOrder

namespace C112Pilot.Feasibility.Model.HalflineGround

/-- Lebesgue measure on strictly positive momenta. -/
def halfline : Measure ℝ := volume.restrict (Ioi 0)

end C112Pilot.Feasibility.Model.HalflineGround

namespace C112Pilot.Feasibility.Model.DirichletCore

abbrev HL2 := Lp ℂ 2 HalflineGround.halfline

/-- Extend the half-line momentum orbital by zero to the full line. -/
def zeroExtend (F : HL2) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun x => F x)

lemma zeroExtend_memLp (F : HL2) : MemLp (zeroExtend F) 2 volume := by
  apply (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
  exact Lp.memLp F

/-- The full-line L2 element is built from the literal indicator function. -/
def zeroExtendLp (F : HL2) : Lp ℂ 2 (volume : Measure ℝ) := (zeroExtend_memLp F).toLp (zeroExtend F)

/-- The source physical wavefunction: genuine inverse L2 Fourier transform
of the literal zero extension, with argument q/(2π) and amplitude (2π)^(-1/2). -/
def physicalWavefunction (F : HL2) (q : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    (𝓕⁻ (zeroExtendLp F) : Lp ℂ 2 (volume : Measure ℝ)) (q / (2 * Real.pi))

/-- Extended literal coordinate moment. Divergent moments retain infinity. -/
def extendedMoment (μ : Measure ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x^2 * ‖f x‖^2) ∂μ

/-- Bounded spectral truncation of the coordinate-square form. -/
def truncatedMoment (μ : Measure ℝ) (n : ℕ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (min (x^2) (n : ℝ) * ‖f x‖^2) ∂μ

end C112Pilot.Feasibility.Model.DirichletCore

namespace C112Pilot.Feasibility.Model.Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*}

/-- Real diagonal expectations in a genuine Hilbert basis. -/
def particleDiagonal (b : HilbertBasis ι ℂ H) (G : H →L[ℂ] H) (k : ι) : ℝ :=
  (inner ℂ (b k) (G (b k))).re

/-- Fixed-basis diagonal positive particle trace, allowing infinite values. For
positive G each summand is its nonnegative diagonal expectation. -/
def positiveParticleTrace (b : HilbertBasis ι ℂ H) (G : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (particleDiagonal b G k)

/-- The continuous-functional-calculus square root of the density. -/
def positiveOperatorSqrt (G : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt G

end C112Pilot.Feasibility.Model.Hilbert

namespace C112Pilot.Feasibility.Model.DirichletCore
open HalflineGround

/-- Physical positive traces defined by monotone bounded coordinate forms on
the positive square root of a density. Claims require density positivity; the
total definitions alone do not impose it. Divergent traces retain infinity. -/
def physicalEnergyTrace {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (G : HL2 →L[ℂ] HL2) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑' k, truncatedMoment halfline n (C112Pilot.Feasibility.Model.Hilbert.positiveOperatorSqrt G (b k))
def physicalPositionTrace {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (G : HL2 →L[ℂ] HL2) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑' k, truncatedMoment volume n (physicalWavefunction (C112Pilot.Feasibility.Model.Hilbert.positiveOperatorSqrt G (b k)))

end C112Pilot.Feasibility.Model.DirichletCore

namespace C112Pilot.Feasibility
open Model.DirichletCore Model.Hilbert

/-- The individual uncentered moments of a normalized finite-moment orbital are integrable
and their product is at least 9/4. -/
theorem normalized_orbital_uncertainty (F : HL2) (hn : ‖F‖ = 1)
    (hE : extendedMoment Model.HalflineGround.halfline F ≠ ⊤)
    (hQ : extendedMoment volume (physicalWavefunction F) ≠ ⊤) :
    Integrable (fun u => u^2 * ‖F u‖^2) Model.HalflineGround.halfline ∧
    Integrable (fun q => q^2 * ‖physicalWavefunction F q‖^2) volume ∧
    (9:ℝ)/4 ≤ (∫ u, u^2 * ‖F u‖^2 ∂Model.HalflineGround.halfline) *
      (∫ q, q^2 * ‖physicalWavefunction F q‖^2) := by
  sorry

/-- The sharp orbital constant is attained by a normalized state with finite literal moments. -/
theorem normalized_orbital_attains :
    ∃ F : HL2, ‖F‖ = 1 ∧
      Integrable (fun u => u^2 * ‖F u‖^2) Model.HalflineGround.halfline ∧
      Integrable (fun q => q^2 * ‖physicalWavefunction F q‖^2) volume ∧
      (∫ u, u^2 * ‖F u‖^2 ∂Model.HalflineGround.halfline) *
        (∫ q, q^2 * ‖physicalWavefunction F q‖^2) = (9:ℝ)/4 := by
  sorry

/-- For each Hilbert basis, the positive trace-one Pauli densities meeting both finite
coordinate budgets exist exactly when the cap product is at least 9/4. -/
theorem positive_density_budget_iff {ι : Type*}
    (b : HilbertBasis ι ℂ HL2) (E₀ Q₀ : ℝ)
    (hE₀ : 0 < E₀) (hQ₀ : 0 ≤ Q₀) :
    (∃ G : HL2 →L[ℂ] HL2, G.IsPositive ∧ (1-G).IsPositive ∧
      positiveParticleTrace b G=1 ∧
      physicalEnergyTrace b G ≤ ENNReal.ofReal E₀ ∧
      physicalPositionTrace b G ≤ ENNReal.ofReal Q₀) ↔
      (9:ℝ)/4 ≤ E₀*Q₀ := by
  sorry

end C112Pilot.Feasibility
