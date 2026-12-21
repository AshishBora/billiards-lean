/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards

/-!
# Semantic-Fidelity & Axiom Audit (`Statements.lean`)

Prints the exact Lean 4 type signatures (`#check`) and axiom dependencies (`#print axioms`) of
every headline theorem in `billiards-lean`. Run `lake env lean Statements.lean` (executed in CI)
to verify zero `sorry`s and standard Lean 4 axioms only (`[propext, Classical.choice, Quot.sound]`
— NEVER `Lean.ofReduceBool`, `Lean.trustCompiler`, or `sorryAx`).
-/

-- Foundational Properties (Defs)
#check @Billiards.ToricRefraction.refractStep_conj_refractStep
#print axioms Billiards.ToricRefraction.refractStep_conj_refractStep

#check @Billiards.ToricRefraction.sumFin_windingReplica_eq_zero
#print axioms Billiards.ToricRefraction.sumFin_windingReplica_eq_zero

#check @Billiards.ToricRefraction.exists_period
#print axioms Billiards.ToricRefraction.exists_period

-- Theorem 1: Universal-Vertex Winding Identity & Non-Revolutionary Criterion
#check @Billiards.ToricRefraction.universal_winding_identity
#print axioms Billiards.ToricRefraction.universal_winding_identity

#check @Billiards.ToricRefraction.not_revolutionary_of_universal
#print axioms Billiards.ToricRefraction.not_revolutionary_of_universal

#check @Billiards.ToricRefraction.complN_not_revolutionary
#print axioms Billiards.ToricRefraction.complN_not_revolutionary

-- Theorem 2: Universal-Pair Insertion & Parity Monotonicity (Exact Replacement for Conjecture 8.3)
#check @Billiards.ToricRefraction.universal_pair_monotonicity
#print axioms Billiards.ToricRefraction.universal_pair_monotonicity

#check @Billiards.ToricRefraction.complN_parity_monotonicity
#print axioms Billiards.ToricRefraction.complN_parity_monotonicity

#check @Billiards.ToricRefraction.complN_not_ensnaring_add_even
#print axioms Billiards.ToricRefraction.complN_not_ensnaring_add_even

-- Theorem 3: Non-Ensnaring Criteria (Universal Vertex in H & Spanning Subgraph of C_m in Hᶜ)
#check @Billiards.ToricRefraction.non_ensnaring_universal_in_H
#print axioms Billiards.ToricRefraction.non_ensnaring_universal_in_H

#check @Billiards.ToricRefraction.non_ensnaring_cycle_subgraph
#print axioms Billiards.ToricRefraction.non_ensnaring_cycle_subgraph

-- Theorem 4: Complete Characterization of compl_n(K_m - e), Exact Orbit Spectrum, & Disproof of Conjecture 8.3
#check @Billiards.ToricRefraction.compl_KmMinusE_iff
#print axioms Billiards.ToricRefraction.compl_KmMinusE_iff

#check @Billiards.ToricRefraction.compl_KmMinusE_orbit_spectrum
#print axioms Billiards.ToricRefraction.compl_KmMinusE_orbit_spectrum

#check @Billiards.ToricRefraction.disproof_conjecture_8_3
#print axioms Billiards.ToricRefraction.disproof_conjecture_8_3

-- Theorem 5: Disproof of Conjecture 9.1 via the 7-Vertex Spider Tree S(2,2,2)
#check @Billiards.ToricRefraction.SpiderDisproof.spider222_connected
#print axioms Billiards.ToricRefraction.SpiderDisproof.spider222_connected

#check @Billiards.ToricRefraction.SpiderDisproof.spider222_acyclic
#print axioms Billiards.ToricRefraction.SpiderDisproof.spider222_acyclic

#check @Billiards.ToricRefraction.SpiderDisproof.spider8_period_132
#print axioms Billiards.ToricRefraction.SpiderDisproof.spider8_period_132

#check @Billiards.ToricRefraction.SpiderDisproof.spider8_windingStone
#print axioms Billiards.ToricRefraction.SpiderDisproof.spider8_windingStone

#check @Billiards.ToricRefraction.SpiderDisproof.spider8_not_ensnaring
#print axioms Billiards.ToricRefraction.SpiderDisproof.spider8_not_ensnaring

#check @Billiards.ToricRefraction.SpiderDisproof.disproof_conjecture_9_1
#print axioms Billiards.ToricRefraction.SpiderDisproof.disproof_conjecture_9_1
