/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

import SolutionDomainFeasibility

/-! Standard-axiom audit and model comparisons for the C112 physical-moment claims. -/

open MeasureTheory Set

/-- The Domain zero extension retains the literal L² value of the source wrapper. -/
example (F : C112PhysicalDomain.HalfL2) :
    C112PhysicalDomain.zeroExtendLp F =
      (let z : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun x => F x)
       let hz : MemLp z 2 volume :=
         (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr (Lp.memLp F)
       hz.toLp z) := rfl

/-- The selected analytic scopes use the same dimensionless position wavefunction. -/
example (F : C112PhysicalDomain.HalfL2) (q : ℝ) :
    C112PhysicalDomain.positionWavefunction F q =
      C112Pilot.Feasibility.Model.DirichletCore.physicalWavefunction F q := rfl

#print axioms _root_.C112PhysicalDomain.physical_form_domain
#print axioms _root_.C112Pilot.Feasibility.normalized_orbital_uncertainty
#print axioms _root_.C112Pilot.Feasibility.normalized_orbital_attains
#print axioms _root_.C112Pilot.Feasibility.positive_density_budget_iff
