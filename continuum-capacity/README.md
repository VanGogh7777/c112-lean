# Fermionic quantum backflow capacity and band spectrum

Lean formalization of Theorem 1 and Proposition 1 in Mark Gladden's
*C112 v0.6, Finite capacity and resource-dependent particle-number advantage
in fermionic quantum backflow*. The adopted paper is in `paper/`.

The proof uses the full-line free propagator and the sharp half-line
position and momentum cuts. It establishes trace-class positive parts
for corrected and ordinary backflow, infinitely many positive modes,
exact fixed-particle filling and finite total capacities. Every
finite-mean Pauli density has strictly smaller expectation than its
operator's capacity. The band result concerns literal positive-momentum
compressions over every nonempty bounded interval. It verifies
injectivity, an absolutely summable rank-one representation and
orthonormal eigenfamilies of arbitrarily large size for both signs.

The paper states the resource-constrained results in Theorems 2 and 3.
This configuration covers the unrestricted spectral and variational
results. The Domain and Feasibility and conditional Gap configurations
have their own preserved model interfaces.

The project uses Lean 4.36.0 and the Mathlib revision in
`lake-manifest.json`. `Challenge.lean` is standalone. `Solution.lean`
imports the same physical model fragment and the proof library.
`Audit.lean` checks the target declarations. The Comparator uses Lean
and NanoDa with an empty definition allowance list.

The AbPh-owned Lean code and included manuscript are under Apache-2.0.
External dependencies retain their own licenses. Mark Gladden
(VanGogh7777) directed the research at EQP AI and maintains the
formalization. AI systems contributed to the manuscript and authored
the Lean proofs. An independent AI proof reviewer checked source fidelity.
