# Continuum capacity and bounded-band spectrum for fermionic backflow

This repository accompanies Mark Gladden’s [C112 v0.6 manuscript](paper/c112_manuscript_v0_6_finaldraft.pdf), *Finite capacity and resource-dependent particle-number advantage in fermionic quantum backflow*. The Lean and Mathlib versions are pinned in `lean-toolchain` and `lake-manifest.json`. The source modules are the exact files checked under the Lean Pool stock project. The aggregate import is `LeanPool.HalflineCapacityBounds.Imports`.

| Manuscript scope | Lean declaration or group | Source file |
| --- | --- | --- |
| Theorem 1 | `C112.continuumTheoremOne_verified` | [`C112Headline.lean`](LeanPool/HalflineCapacityBounds/C112Headline.lean) |
| Proposition 1 | `C112.ordinaryBandCompression_injective`, `C112.ordinaryBandCompression_nuclear`, `C112.ordinaryBandCompression_modes` | [`C112BandProposition.lean`](LeanPool/HalflineCapacityBounds/C112BandProposition.lean) |
| Physical form domain | `C112PhysicalDomain.physical_form_domain` | [`SolutionDomain.lean`](LeanPool/HalflineCapacityBounds/SolutionDomain.lean) |
| One-particle feasibility | `C112Pilot.Feasibility.normalized_orbital_uncertainty`, `C112Pilot.Feasibility.normalized_orbital_attains`, `C112Pilot.Feasibility.positive_density_budget_iff` | [`SolutionFeasibility.lean`](LeanPool/HalflineCapacityBounds/SolutionFeasibility.lean) |
| Exact affine-envelope inequalities and endpoint | `C112DRE11.uniform_exact_lower_sub_upper`, `C112DRE11.endpoint_30_exact_gap`, `C112DRE11.uniform_lower_sub_upper` | [`C112DRE11UniformGap.lean`](LeanPool/HalflineCapacityBounds/C112DRE11UniformGap.lean) |
| Conditional capacity transfer, with the lower-chord and upper-line hypotheses | `C112DRE11.exact_capacity_gap_from_native_bounds` | [`C112DRE11CapacityTransfer.lean`](LeanPool/HalflineCapacityBounds/C112DRE11CapacityTransfer.lean) |

Mark Gladden authored the manuscript and directed the research. AI systems wrote the Lean proofs. The manuscript and these sources are distributed under the [Apache-2.0 license](LICENSE).
