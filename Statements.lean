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

-- ============================================================================
-- Part II: Grid-Polygon Billiards (Square Grid G_4 & Triangular Grid G_3)
-- ============================================================================

-- Lemma 1: Single-Pane Gluing–Transposition Principle (Abstract, G_4, and G_3)
#check @Billiards.GridBilliards.FinPerm.cycleCount_glue_diff
#print axioms Billiards.GridBilliards.FinPerm.cycleCount_glue_diff

#check @Billiards.GridBilliards.FinPerm.cycleCount_glue_same
#print axioms Billiards.GridBilliards.FinPerm.cycleCount_glue_same

#check @Billiards.GridBilliards.FinPerm.cycleCount_glue_pm_one
#print axioms Billiards.GridBilliards.FinPerm.cycleCount_glue_pm_one

#check @Billiards.GridBilliards.SqAssembly.sq_no_interior_loop
#print axioms Billiards.GridBilliards.SqAssembly.sq_no_interior_loop

#check @Billiards.GridBilliards.SqAssembly.cycleCount_glueEdge_pm_one
#print axioms Billiards.GridBilliards.SqAssembly.cycleCount_glueEdge_pm_one

#check @Billiards.GridBilliards.TriAssembly.tri_no_interior_loop
#print axioms Billiards.GridBilliards.TriAssembly.tri_no_interior_loop

#check @Billiards.GridBilliards.TriAssembly.cycleCount_glueEdge_pm_one
#print axioms Billiards.GridBilliards.TriAssembly.cycleCount_glueEdge_pm_one

-- Theorem 1: Exact Parity & Winding Identities (Both Grids, Arbitrary h ≥ 0) + Ergodicity Obstruction
#check @Billiards.GridBilliards.sq_parity_law
#print axioms Billiards.GridBilliards.sq_parity_law

#check @Billiards.GridBilliards.sq_ergodic_parity_obstruction
#print axioms Billiards.GridBilliards.sq_ergodic_parity_obstruction

#check @Billiards.GridBilliards.sq_cycle_winding_and_len
#print axioms Billiards.GridBilliards.sq_cycle_winding_and_len

#check @Billiards.GridBilliards.sq_total_winding
#print axioms Billiards.GridBilliards.sq_total_winding

#check @Billiards.GridBilliards.tri_parity_law
#print axioms Billiards.GridBilliards.tri_parity_law

#check @Billiards.GridBilliards.tri_ergodic_parity_obstruction
#print axioms Billiards.GridBilliards.tri_ergodic_parity_obstruction

#check @Billiards.GridBilliards.tri_cycle_min_len
#print axioms Billiards.GridBilliards.tri_cycle_min_len

-- Theorem 2: Sharp Dual-Betti Topological Upper Bound (Both Grids, Arbitrary h ≥ 0)
#check @Billiards.GridBilliards.sq_dual_betti_bound
#print axioms Billiards.GridBilliards.sq_dual_betti_bound

#check @Billiards.GridBilliards.tri_dual_betti_bound
#print axioms Billiards.GridBilliards.tri_dual_betti_bound

#check @Billiards.GridBilliards.dual_betti_euler_bound
#print axioms Billiards.GridBilliards.dual_betti_euler_bound

-- Theorem 3: Universal All-Genera Sharp Area & Perimeter Bounds + Kernel-Verified Witnesses
#check @Billiards.GridBilliards.sq_universal_all_genera_bounds
#print axioms Billiards.GridBilliards.sq_universal_all_genera_bounds

#check @Billiards.GridBilliards.tri_universal_all_genera_bounds
#print axioms Billiards.GridBilliards.tri_universal_all_genera_bounds

#check @Billiards.GridBilliards.sqUnitSquare_sharp
#print axioms Billiards.GridBilliards.sqUnitSquare_sharp

#check @Billiards.GridBilliards.sqTwoByTwo_sharp
#print axioms Billiards.GridBilliards.sqTwoByTwo_sharp

#check @Billiards.GridBilliards.sqDiagPair_sharp
#print axioms Billiards.GridBilliards.sqDiagPair_sharp

#check @Billiards.GridBilliards.sqThreeByThreeRing_sharp
#print axioms Billiards.GridBilliards.sqThreeByThreeRing_sharp

#check @Billiards.GridBilliards.triUnitTriangle_sharp
#print axioms Billiards.GridBilliards.triUnitTriangle_sharp

#check @Billiards.GridBilliards.triUnitHexagon_sharp
#print axioms Billiards.GridBilliards.triUnitHexagon_sharp

#check @Billiards.GridBilliards.ringOf6Hexagons_sharp
#print axioms Billiards.GridBilliards.ringOf6Hexagons_sharp

-- Theorem 4: Partial Resolution & Infinite All-Genera Simultaneous Equality Family for Zhu 4.3 & 4.4
#check @Billiards.GridBilliards.zhu_conj_4_4_one_pane_reducible
#print axioms Billiards.GridBilliards.zhu_conj_4_4_one_pane_reducible

#check @Billiards.GridBilliards.zhu_conj_4_3_outer_one_pane_reducible
#print axioms Billiards.GridBilliards.zhu_conj_4_3_outer_one_pane_reducible

#check @Billiards.GridBilliards.ringChain_simultaneous_equality
#print axioms Billiards.GridBilliards.ringChain_simultaneous_equality

-- ============================================================================
-- Part III: Rational No-Slip Billiards (GL(3, Q) & GL(3, Q(√3)))
-- ============================================================================

-- Foundations: Irrationality of √2 and √3 over Q
#check @Billiards.NoSlip.Q.sq_ne_two
#print axioms Billiards.NoSlip.Q.sq_ne_two

#check @Billiards.NoSlip.Q.sq_ne_three
#print axioms Billiards.NoSlip.Q.sq_ne_three

-- Theorem 1: Physical No-Slip Collision Matrix, Energy Invariance, Two-Wall Trace & Cayley–Hamilton
#check @Billiards.NoSlip.R_phys_sq
#print axioms Billiards.NoSlip.R_phys_sq

#check @Billiards.NoSlip.R_phys_det
#print axioms Billiards.NoSlip.R_phys_det

#check @Billiards.NoSlip.R_phys_tr
#print axioms Billiards.NoSlip.R_phys_tr

#check @Billiards.NoSlip.R_phys_energy
#print axioms Billiards.NoSlip.R_phys_energy

#check @Billiards.NoSlip.twoWall_det
#print axioms Billiards.NoSlip.twoWall_det

#check @Billiards.NoSlip.twoWall_tr
#print axioms Billiards.NoSlip.twoWall_tr

#check @Billiards.NoSlip.twoWall_cayley_hamilton
#print axioms Billiards.NoSlip.twoWall_cayley_hamilton

-- Theorem 2: Monic Chebyshev Trace Identity, Rational Root Theorem & Rational Crystallographic Collapse
#check @Billiards.NoSlip.chebPoly_monic
#print axioms Billiards.NoSlip.chebPoly_monic

#check @Billiards.NoSlip.rational_root_monic
#print axioms Billiards.NoSlip.rational_root_monic

#check @Billiards.NoSlip.twoWall_tr_pow
#print axioms Billiards.NoSlip.twoWall_tr_pow

#check @Billiards.NoSlip.twoWall_ne_id
#print axioms Billiards.NoSlip.twoWall_ne_id

#check @Billiards.NoSlip.twoWall_sq_eq_id_iff
#print axioms Billiards.NoSlip.twoWall_sq_eq_id_iff

#check @Billiards.NoSlip.twoWall_cube_eq_id_iff
#print axioms Billiards.NoSlip.twoWall_cube_eq_id_iff

#check @Billiards.NoSlip.chebyshev_collapse_param
#print axioms Billiards.NoSlip.chebyshev_collapse_param

#check @Billiards.NoSlip.rational_crystallographic_collapse
#print axioms Billiards.NoSlip.rational_crystallographic_collapse

#check @Billiards.NoSlip.uniform_disk_strip_infinite_order
#print axioms Billiards.NoSlip.uniform_disk_strip_infinite_order

#check @Billiards.NoSlip.uniform_disk_corner_infinite_order
#print axioms Billiards.NoSlip.uniform_disk_corner_infinite_order

#check @Billiards.NoSlip.wedge_120_no_rational_finite_order
#print axioms Billiards.NoSlip.wedge_120_no_rational_finite_order

-- Theorem 3: Universal γ-Independent Strip Conservation Law, Boundedness & Rational Periodicity Dichotomy
#check @Billiards.NoSlip.stripInvariant_conserved
#print axioms Billiards.NoSlip.stripInvariant_conserved

#check @Billiards.NoSlip.strip_energy_conserved
#print axioms Billiards.NoSlip.strip_energy_conserved

#check @Billiards.NoSlip.strip_boundedness
#print axioms Billiards.NoSlip.strip_boundedness

#check @Billiards.NoSlip.strip_rational_periodicity_iff
#print axioms Billiards.NoSlip.strip_rational_periodicity_iff

-- Theorem 4: Universal (-1)^m Spatial Return Slope & Automatic Odd-Cycle Involution
#check @Billiards.NoSlip.cross_dot_identity
#print axioms Billiards.NoSlip.cross_dot_identity

#check @Billiards.NoSlip.legSlopeRaw_eq_legSlope
#print axioms Billiards.NoSlip.legSlopeRaw_eq_legSlope

#check @Billiards.NoSlip.cycle_return_slope_eq_neg_one_pow
#print axioms Billiards.NoSlip.cycle_return_slope_eq_neg_one_pow

#check @Billiards.NoSlip.odd_cycle_affine_involution
#print axioms Billiards.NoSlip.odd_cycle_affine_involution

-- Theorem 5: Rational Polygon Group Rigidity & Exact Finite Groups (G_rect(1) ≅ S₄, G_3(1/2) ≅ V₄, G_3(2) ≅ S₄)
#check @Billiards.NoSlip.rectangle_group_finite_iff_one
#print axioms Billiards.NoSlip.rectangle_group_finite_iff_one

#check @Billiards.NoSlip.rectGroup24_closed_and_profile
#print axioms Billiards.NoSlip.rectGroup24_closed_and_profile

#check @Billiards.NoSlip.eq_triangle_rational_finite_iff
#print axioms Billiards.NoSlip.eq_triangle_rational_finite_iff

#check @Billiards.NoSlip.triGroup4_closed_and_word
#print axioms Billiards.NoSlip.triGroup4_closed_and_word

#check @Billiards.NoSlip.triGroup24_closed_and_profile
#print axioms Billiards.NoSlip.triGroup24_closed_and_profile

-- ============================================================================
-- Part IV: Generalized Convex Stadia (Exact Algebraic Stability & Donnay Collapse)
-- ============================================================================

-- Theorem 1: Universal Symmetric 2×2 Wavefront Monodromy Trace Factorization
#check @Billiards.Stadia.Mat2Q.reflMat_det
#print axioms Billiards.Stadia.Mat2Q.reflMat_det

#check @Billiards.Stadia.Mat2Q.flightMat_det
#print axioms Billiards.Stadia.Mat2Q.flightMat_det

#check @Billiards.Stadia.Mat2Q.mul_det
#print axioms Billiards.Stadia.Mat2Q.mul_det

#check @Billiards.Stadia.Mat2Q.reflMat_zero_comm_flight
#print axioms Billiards.Stadia.Mat2Q.reflMat_zero_comm_flight

#check @Billiards.Stadia.Mat2Q.half_period_trace_general
#print axioms Billiards.Stadia.Mat2Q.half_period_trace_general

#check @Billiards.Stadia.Mat2Q.half_period_trace_factor_eq_c
#print axioms Billiards.Stadia.Mat2Q.half_period_trace_factor_eq_c

#check @Billiards.Stadia.Mat2Q.half_period_trace_factor_eq_L
#print axioms Billiards.Stadia.Mat2Q.half_period_trace_factor_eq_L

#check @Billiards.Stadia.Mat2Q.full_period_trace_sq
#print axioms Billiards.Stadia.Mat2Q.full_period_trace_sq

#check @Billiards.Stadia.Mat2Q.elliptic_iff_box_hyperbola
#print axioms Billiards.Stadia.Mat2Q.elliptic_iff_box_hyperbola

-- Theorem 2: Complete Exact Rational Classification & Strict Nesting of Apex-to-Apex Orbits A_k
#check @Billiards.Stadia.apex_elliptic_iff
#print axioms Billiards.Stadia.apex_elliptic_iff

#check @Billiards.Stadia.apex_strict_nesting
#print axioms Billiards.Stadia.apex_strict_nesting

#check @Billiards.Stadia.apex_strict_nesting_witness
#print axioms Billiards.Stadia.apex_strict_nesting_witness

#check @Billiards.Stadia.apex_higher_period_necessary
#print axioms Billiards.Stadia.apex_higher_period_necessary

#check @Billiards.Stadia.apex_k0_oblate_iff
#print axioms Billiards.Stadia.apex_k0_oblate_iff

#check @Billiards.Stadia.apex_k0_Cp_iff
#print axioms Billiards.Stadia.apex_k0_Cp_iff

#check @Billiards.Stadia.apex_k0_Cp_circular
#print axioms Billiards.Stadia.apex_k0_Cp_circular

-- Theorem 3: Global Non-Degenerate Birkhoff KAM Twist τ₁ > 0 for Horizontal 2-Bounce Orbits
#check @Billiards.Stadia.birkhoffTwist_curvature_equiv
#print axioms Billiards.Stadia.birkhoffTwist_curvature_equiv

#check @Billiards.Stadia.birkhoff_twist_pos_oblate
#print axioms Billiards.Stadia.birkhoff_twist_pos_oblate

#check @Billiards.Stadia.birkhoff_twist_pos_Cp
#print axioms Billiards.Stadia.birkhoff_twist_pos_Cp

-- Theorem 4: Period-4 Cap-Only Rectangles (Universal Hyperbolicity vs. Elliptic Pockets & 1:2 Line)
#check @Billiards.Stadia.rect_hyperbolic_ellipse
#print axioms Billiards.Stadia.rect_hyperbolic_ellipse

#check @Billiards.Stadia.rect_hyperbolic_superelliptical
#print axioms Billiards.Stadia.rect_hyperbolic_superelliptical

#check @Billiards.Stadia.rect_parabolic_line_p32
#print axioms Billiards.Stadia.rect_parabolic_line_p32

#check @Billiards.Stadia.rect_elliptic_lower_pocket
#print axioms Billiards.Stadia.rect_elliptic_lower_pocket

#check @Billiards.Stadia.rect_elliptic_upper_pocket
#print axioms Billiards.Stadia.rect_elliptic_upper_pocket

-- Theorem 5: Generalized Donnay Threshold & Ray-Admissible C² Smoothing Dichotomy
#check @Billiards.Stadia.donnay_threshold_Qp
#print axioms Billiards.Stadia.donnay_threshold_Qp

#check @Billiards.Stadia.donnay_threshold_ellipse
#print axioms Billiards.Stadia.donnay_threshold_ellipse

#check @Billiards.Stadia.donnay_threshold_Q4
#print axioms Billiards.Stadia.donnay_threshold_Q4

#check @Billiards.Stadia.qpDerivNum_pos
#print axioms Billiards.Stadia.qpDerivNum_pos

#check @Billiards.Stadia.donnay_Qp_admissibility_identity
#print axioms Billiards.Stadia.donnay_Qp_admissibility_identity

#check @Billiards.Stadia.phiCpDenom_pos
#print axioms Billiards.Stadia.phiCpDenom_pos

#check @Billiards.Stadia.donnay_collapse_Cp_endpoints
#print axioms Billiards.Stadia.donnay_collapse_Cp_endpoints

#check @Billiards.Stadia.donnay_Cp_admissibility_identity
#print axioms Billiards.Stadia.donnay_Cp_admissibility_identity

#check @Billiards.Stadia.donnay_Cp_admissible_iff
#print axioms Billiards.Stadia.donnay_Cp_admissible_iff

#check @Billiards.Stadia.donnay_C3_always_admissible
#print axioms Billiards.Stadia.donnay_C3_always_admissible

#check @Billiards.Stadia.donnay_C4_admissible_iff
#print axioms Billiards.Stadia.donnay_C4_admissible_iff

#check @Billiards.Stadia.donnay_C4_a1_inadmissible
#print axioms Billiards.Stadia.donnay_C4_a1_inadmissible

-- ============================================================================
-- Part V: Strictly Convex C^ω Quartic Ovals & Certified Wojtkowski Cones
-- ============================================================================

-- Theorem 1: Exact Global Strict Convexity of Q_{α,β,0}(a) and E_γ(a)
#check @Billiards.SmoothOvals.K_E_eq_general
#print axioms Billiards.SmoothOvals.K_E_eq_general

#check @Billiards.SmoothOvals.quartic_stadium_strict_convex
#print axioms Billiards.SmoothOvals.quartic_stadium_strict_convex

#check @Billiards.SmoothOvals.quartic_stadium_grad_pos
#print axioms Billiards.SmoothOvals.quartic_stadium_grad_pos

#check @Billiards.SmoothOvals.cross_quartic_strict_convex_pos
#print axioms Billiards.SmoothOvals.cross_quartic_strict_convex_pos

#check @Billiards.SmoothOvals.cross_quartic_strict_convex_neg
#print axioms Billiards.SmoothOvals.cross_quartic_strict_convex_neg

#check @Billiards.SmoothOvals.cross_quartic_strict_convex_iff
#print axioms Billiards.SmoothOvals.cross_quartic_strict_convex_iff

-- Theorems 2 & 3: Simultaneous Axis Hyperbolicity, Diagonal Coexistence, Period-4 Diamond & Square
#check @Billiards.SmoothOvals.axis_product_invariant
#print axioms Billiards.SmoothOvals.axis_product_invariant

#check @Billiards.SmoothOvals.ellipse_axes_never_both_hyperbolic
#print axioms Billiards.SmoothOvals.ellipse_axes_never_both_hyperbolic

#check @Billiards.SmoothOvals.cross_quartic_simultaneous_axis_hyperbolic
#print axioms Billiards.SmoothOvals.cross_quartic_simultaneous_axis_hyperbolic

#check @Billiards.SmoothOvals.diagonal_orbit_coexistence
#print axioms Billiards.SmoothOvals.diagonal_orbit_coexistence

#check @Billiards.SmoothOvals.diamond_monodromy_factor
#print axioms Billiards.SmoothOvals.diamond_monodromy_factor

#check @Billiards.SmoothOvals.diamond_ellipse_parabolic
#print axioms Billiards.SmoothOvals.diamond_ellipse_parabolic

#check @Billiards.SmoothOvals.diamond_universally_defocusing_E
#print axioms Billiards.SmoothOvals.diamond_universally_defocusing_E

#check @Billiards.SmoothOvals.square_orbit_quarter_trace
#print axioms Billiards.SmoothOvals.square_orbit_quarter_trace

-- Theorem 4 (Q2-A): First Birkhoff Twist & α⁻¹ Blow-Up on Smoothed-Stadium Quartics
#check @Billiards.SmoothOvals.tau1_ellipse_check
#print axioms Billiards.SmoothOvals.tau1_ellipse_check

#check @Billiards.SmoothOvals.tau1_smoothed_stadium_formula
#print axioms Billiards.SmoothOvals.tau1_smoothed_stadium_formula

#check @Billiards.SmoothOvals.tau1_smoothed_stadium_neg
#print axioms Billiards.SmoothOvals.tau1_smoothed_stadium_neg

-- Theorem 5 (Q2-B): Certified Macroscopic Wojtkowski Defocusing Cones on E₂(1)
#check @Billiards.SmoothOvals.wojtStepMat_apply
#print axioms Billiards.SmoothOvals.wojtStepMat_apply

#check @Billiards.SmoothOvals.wojtkowski_cone_invariance
#print axioms Billiards.SmoothOvals.wojtkowski_cone_invariance

#check @Billiards.SmoothOvals.E2_cap_curvature_lower_bound
#print axioms Billiards.SmoothOvals.E2_cap_curvature_lower_bound

#check @Billiards.SmoothOvals.E2_cap_chord_lower_bounds
#print axioms Billiards.SmoothOvals.E2_cap_chord_lower_bounds

#check @Billiards.SmoothOvals.E2_K4_cone_certified
#print axioms Billiards.SmoothOvals.E2_K4_cone_certified

-- ============================================================================
-- Part VI: Certified Uniformly Hyperbolic Topological Horseshoe on E₂(1)
-- ============================================================================

-- Module 1: Zero-Sqrt Exact Rational & Scaled-Integer Interval Arithmetic
#check @Billiards.Horseshoe.IQ.add_mem
#print axioms Billiards.Horseshoe.IQ.add_mem

#check @Billiards.Horseshoe.IQ.sub_mem
#print axioms Billiards.Horseshoe.IQ.sub_mem

#check @Billiards.Horseshoe.IQ.mul_mem
#print axioms Billiards.Horseshoe.IQ.mul_mem

#check @Billiards.Horseshoe.IQ.sq_mem
#print axioms Billiards.Horseshoe.IQ.sq_mem

#check @Billiards.Horseshoe.IQ.divPos_mem
#print axioms Billiards.Horseshoe.IQ.divPos_mem

#check @Billiards.Horseshoe.sqrt_bracket_sound
#print axioms Billiards.Horseshoe.sqrt_bracket_sound

#check @Billiards.Horseshoe.inv_sqrt_bracket_sound
#print axioms Billiards.Horseshoe.inv_sqrt_bracket_sound

#check @Billiards.Horseshoe.unit_dot_sum_pos_of_brackets
#print axioms Billiards.Horseshoe.unit_dot_sum_pos_of_brackets

#check @Billiards.Horseshoe.unit_dot_sum_neg_of_brackets
#print axioms Billiards.Horseshoe.unit_dot_sum_neg_of_brackets

#check @Billiards.Horseshoe.IInt.sqrtS_mem
#print axioms Billiards.Horseshoe.IInt.sqrtS_mem

-- Module 2: Exact 52-State SFT, D₄ Quotient, Collatz–Wielandt & Primitivity
#check @Billiards.Horseshoe.M4_charpoly
#print axioms Billiards.Horseshoe.M4_charpoly

#check @Billiards.Horseshoe.A52_lumps_to_M4
#print axioms Billiards.Horseshoe.A52_lumps_to_M4

#check @Billiards.Horseshoe.collatz_wielandt_lower_bound
#print axioms Billiards.Horseshoe.collatz_wielandt_lower_bound

#check @Billiards.Horseshoe.SFT_primitivity_and_traces
#print axioms Billiards.Horseshoe.SFT_primitivity_and_traces

-- Module 3: Certified Uniformly Hyperbolic Horseshoe on E₂(1)
#check @Billiards.Horseshoe.E2_cap_y_lower_bound
#print axioms Billiards.Horseshoe.E2_cap_y_lower_bound

#check @Billiards.Horseshoe.arcs_pairwise_disjoint
#print axioms Billiards.Horseshoe.arcs_pairwise_disjoint

#check @Billiards.Horseshoe.variational_25_triples_certified
#print axioms Billiards.Horseshoe.variational_25_triples_certified

#check @Billiards.Horseshoe.wojtkowski_quad_expansion_lemma
#print axioms Billiards.Horseshoe.wojtkowski_quad_expansion_lemma

#check @Billiards.Horseshoe.E2_13_edges_wojtkowski_certified
#print axioms Billiards.Horseshoe.E2_13_edges_wojtkowski_certified

-- ============================================================================
-- Part VII: Rational Confocal Elliptical Billiards, Full 2-Torsion Collapse & Congruent Numbers
-- ============================================================================

-- Module 1: Split Weierstrass Elliptic Curves over Q
#check @Billiards.PonceletArithmetic.SplitCurve.Point.double_T1
#print axioms Billiards.PonceletArithmetic.SplitCurve.Point.double_T1

#check @Billiards.PonceletArithmetic.SplitCurve.Point.double_T2
#print axioms Billiards.PonceletArithmetic.SplitCurve.Point.double_T2

#check @Billiards.PonceletArithmetic.SplitCurve.Point.double_T3
#print axioms Billiards.PonceletArithmetic.SplitCurve.Point.double_T3

#check @Billiards.PonceletArithmetic.SplitCurve.Point.double_eq_T1_iff
#print axioms Billiards.PonceletArithmetic.SplitCurve.Point.double_eq_T1_iff

#check @Billiards.PonceletArithmetic.SplitCurve.Point.double_eq_T2_iff
#print axioms Billiards.PonceletArithmetic.SplitCurve.Point.double_eq_T2_iff

#check @Billiards.PonceletArithmetic.SplitCurve.Point.double_eq_T3_iff
#print axioms Billiards.PonceletArithmetic.SplitCurve.Point.double_eq_T3_iff

-- Theorem 1: Quadratic-Twist Full-2-Torsion Reduction & Confocal Duality Involution
#check @Billiards.PonceletArithmetic.ConfocalParams.full_two_torsion
#print axioms Billiards.PonceletArithmetic.ConfocalParams.full_two_torsion

#check @Billiards.PonceletArithmetic.ConfocalParams.confocalDual_involutive
#print axioms Billiards.PonceletArithmetic.ConfocalParams.confocalDual_involutive

#check @Billiards.PonceletArithmetic.ConfocalParams.confocalDual_elliptic_iff
#print axioms Billiards.PonceletArithmetic.ConfocalParams.confocalDual_elliptic_iff

#check @Billiards.PonceletArithmetic.ConfocalParams.dualIso_P0
#print axioms Billiards.PonceletArithmetic.ConfocalParams.dualIso_P0

#check @Billiards.PonceletArithmetic.ConfocalParams.dualIso_T_lam
#print axioms Billiards.PonceletArithmetic.ConfocalParams.dualIso_T_lam

#check @Billiards.PonceletArithmetic.ConfocalParams.dualIso_T_1
#print axioms Billiards.PonceletArithmetic.ConfocalParams.dualIso_T_1

-- Theorem 3: Exact Doubling Identities, All 8 Rational Parametrizations & T_{a²} Impossibilities
#check @Billiards.PonceletArithmetic.double_P0_U_sub_Dlam
#print axioms Billiards.PonceletArithmetic.double_P0_U_sub_Dlam

#check @Billiards.PonceletArithmetic.double_P0_x_sub_lam
#print axioms Billiards.PonceletArithmetic.double_P0_x_sub_lam

#check @Billiards.PonceletArithmetic.N3_ell_closure
#print axioms Billiards.PonceletArithmetic.N3_ell_closure

#check @Billiards.PonceletArithmetic.N4_ell_closure
#print axioms Billiards.PonceletArithmetic.N4_ell_closure

#check @Billiards.PonceletArithmetic.N4_hyp_closure
#print axioms Billiards.PonceletArithmetic.N4_hyp_closure

#check @Billiards.PonceletArithmetic.N6_ell_closure
#print axioms Billiards.PonceletArithmetic.N6_ell_closure

#check @Billiards.PonceletArithmetic.N6_hyp1_closure
#print axioms Billiards.PonceletArithmetic.N6_hyp1_closure

#check @Billiards.PonceletArithmetic.N6_hyp2_closure
#print axioms Billiards.PonceletArithmetic.N6_hyp2_closure

#check @Billiards.PonceletArithmetic.N8_ell_closure
#print axioms Billiards.PonceletArithmetic.N8_ell_closure

#check @Billiards.PonceletArithmetic.N8_hyp_closure
#print axioms Billiards.PonceletArithmetic.N8_hyp_closure

#check @Billiards.PonceletArithmetic.no_Ta2_branch_2
#print axioms Billiards.PonceletArithmetic.no_Ta2_branch_2

#check @Billiards.PonceletArithmetic.no_Ta2_branch_3
#print axioms Billiards.PonceletArithmetic.no_Ta2_branch_3

#check @Billiards.PonceletArithmetic.no_Ta2_branch_4
#print axioms Billiards.PonceletArithmetic.no_Ta2_branch_4

-- Theorem 4 & Corollary 4.2: Congruent Numbers ↔ j = 1728 Confocal Billiards & E_{√2} Uniqueness
#check @Billiards.PonceletArithmetic.billiard_to_right_triangle_area
#print axioms Billiards.PonceletArithmetic.billiard_to_right_triangle_area

#check @Billiards.PonceletArithmetic.right_triangle_to_billiard
#print axioms Billiards.PonceletArithmetic.right_triangle_to_billiard

#check @Billiards.PonceletArithmetic.elliptic_billiard_iso_congruent_curve
#print axioms Billiards.PonceletArithmetic.elliptic_billiard_iso_congruent_curve

#check @Billiards.PonceletArithmetic.confocalDual_hyperbolicMidpoint
#print axioms Billiards.PonceletArithmetic.confocalDual_hyperbolicMidpoint

#check @Billiards.PonceletArithmetic.midpoint_billiard_aperiodic
#print axioms Billiards.PonceletArithmetic.midpoint_billiard_aperiodic

#check @Billiards.PonceletArithmetic.quartic_N8_ell_sqrt2_no_rat_root
#print axioms Billiards.PonceletArithmetic.quartic_N8_ell_sqrt2_no_rat_root

#check @Billiards.PonceletArithmetic.quartic_N8_hyp_sqrt2_no_rat_root
#print axioms Billiards.PonceletArithmetic.quartic_N8_hyp_sqrt2_no_rat_root

#check @Billiards.PonceletArithmetic.unique_periodic_on_sqrt2
#print axioms Billiards.PonceletArithmetic.unique_periodic_on_sqrt2

-- Theorem 2 & Theorem 5: Mazur Full-2-Torsion Period Collapse & Elementary X₁(2, 10) Reduction
#check @Billiards.PonceletArithmetic.confocal_period_collapse
#print axioms Billiards.PonceletArithmetic.confocal_period_collapse

#check @Billiards.PonceletArithmetic.tate_cubic_factor
#print axioms Billiards.PonceletArithmetic.tate_cubic_factor

#check @Billiards.PonceletArithmetic.tate_X1_2_10_identity
#print axioms Billiards.PonceletArithmetic.tate_X1_2_10_identity

#check @Billiards.PonceletArithmetic.tate_full_two_torsion_impossible
#print axioms Billiards.PonceletArithmetic.tate_full_two_torsion_impossible
