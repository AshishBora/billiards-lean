# `billiards-lean`

Zero-dependency Lean 4 (`v4.23.0`) formalization of four mathematical billiards theories:

- **Part I — Toric Combinatorial Refraction Billiards** (`Billiards/ToricRefraction/`): complete
  resolution and disproofs of open conjectures on ensnaring and revolutionary toric refraction graphs
  (including the 7-vertex spider tree $S(2,2,2)$ disproof of Conjecture 9.1 and the $K_m - e$
  characterization & disproof of Conjecture 8.3).
- **Part II — Grid-Polygon Billiards with Holes** (`Billiards/GridBilliards/`): exact parity and
  winding laws, sharp dual-Betti topological upper bounds, universal all-genera area and perimeter
  bounds on both the square grid $\mathcal{G}_4$ and equilateral triangular grid $\mathcal{G}_3$,
  and partial resolution + infinite all-genera simultaneous equality family for Zhu's Conjectures
  4.3 and 4.4.
- **Part III — Rational No-Slip Billiards** (`Billiards/NoSlip/`): exact $GL(3, \mathbb{Q})$ /
  $GL(3, \mathbb{Q}(\sqrt{3}))$ formalization of 2D elastic no-slip collisions, sharp rational
  crystallographic collapse eliminating orders $k \in \{4, 6\}$ and all $k \ge 4$ via monic
  Chebyshev polynomials, the universal $\gamma$-independent strip conservation law and rational
  periodicity dichotomy, the universal $(-1)^m$ spatial return slope, and exact finite polygon
  velocity groups $G_{\mathrm{rect}}(1) \cong S_4$, $G_3(1/2) \cong V_4$, and $G_3(2) \cong S_4$.
- **Part IV — Generalized Convex Stadia** (`Billiards/Stadia/`): exact $2 \times 2$ wavefront
  monodromy factorization, complete rational classification and strict nesting of the infinite
  apex-to-apex orbit family $\mathcal{A}_k$, global strict positivity of the Birkhoff KAM twist
  $\tau_1 > 0$ across all oblate elliptical and $C^2$ algebraic stadia, exact Period-4 Rectangle
  hyperbolicity vs. sub-elliptical elliptic pockets and $1{:}2$ parabolic line, and the generalized
  Donnay threshold $a_{\mathrm{crit}}(p) = 2/\sqrt{p}$ with universal collapse ($a_{\mathrm{crit}} = 0$)
  under $C^2$ smoothing.

---

## Verified Modules & Headline Theorems

### Part I: Toric Combinatorial Refraction Billiards (`Billiards/ToricRefraction/`)

1. **`Billiards/ToricRefraction/Defs.lean`** — Foundational toric refraction dynamics, involution
   conjugacy (`refractStep_conj_refractStep`), zero-sum replica winding identity
   (`sumFin_windingReplica_eq_zero`), and periodicity (`exists_period`).
2. **`Billiards/ToricRefraction/UniversalVertex.lean`** — **Theorems 1 & 2:**
   - Universal-vertex winding identity (`universal_winding_identity`) and non-revolutionary
     criterion (`not_revolutionary_of_universal`, `complN_not_revolutionary`).
   - Universal-pair insertion and parity monotonicity (`universal_pair_monotonicity`,
     `complN_parity_monotonicity`, `complN_not_ensnaring_add_even`).
3. **`Billiards/ToricRefraction/NonEnsnaringCriteria.lean`** — **Theorem 3:**
   - Non-ensnaring criteria via a universal vertex in $H$ (`non_ensnaring_universal_in_H`) and
     spanning cycle subgraph in $H^c$ (`non_ensnaring_cycle_subgraph`).
4. **`Billiards/ToricRefraction/CompleteMinusEdge.lean`** — **Theorem 4:**
   - Complete characterization of $\operatorname{compl}_n(K_m - e)$ (`compl_KmMinusE_iff`), exact
     orbit spectrum (`compl_KmMinusE_orbit_spectrum`), and disproof of Conjecture 8.3
     (`disproof_conjecture_8_3`).
5. **`Billiards/ToricRefraction/SpiderDisproof.lean`** — **Theorem 5:**
   - Pure kernel-verified disproof of Conjecture 9.1 via the 7-vertex spider tree $S(2, 2, 2)$
     (`spider222_connected`, `spider222_acyclic`, `spider8_period_132`, `spider8_windingStone`,
     `spider8_not_ensnaring`, `disproof_conjecture_9_1`).

---

### Part II: Grid-Polygon Billiards (`Billiards/GridBilliards/`)

6. **`Billiards/GridBilliards/Defs.lean`** — **Foundations & Lemma 1 (Single-Pane Gluing–Transposition Principle):**
   - Finite permutations `FinPerm α`, computable cycle decomposition `cycleDecomp` / `cycleCount`,
     uniqueness across all valid decompositions (`isCycleDecomp_length_eq`), and **Lemma 1**
     (`FinPerm.cycleCount_glue_diff`, `FinPerm.cycleCount_glue_same`, `FinPerm.cycleCount_glue_pm_one`).
   - Exact finite-combinatorial models of $\mathcal{G}_4$ square-grid assemblies (`SqAssembly`) and
     $\mathcal{G}_3$ triangular-grid assemblies (`TriAssembly`), with $\mathbb{Z}^2$
     midpoint-monotonicity proofs of the **No-Interior-Loop Property** (`SqAssembly.sq_no_interior_loop`,
     `TriAssembly.tri_no_interior_loop`) and single-pane gluing (`SqAssembly.cycleCount_glueEdge_pm_one`,
     `TriAssembly.cycleCount_glueEdge_pm_one`).

7. **`Billiards/GridBilliards/ParityAndTopology.lean`** — **Theorems 1 & 2 (Parity, Winding & Dual-Betti Bounds):**
   - **Theorem 1 ($\mathcal{G}_4$):** `sq_parity_law` ($c \equiv A + I \equiv A + L/2 \pmod 2$, $2 \mid L$),
     `sq_cycle_winding_and_len` (every cycle has $b(\gamma) - w(\gamma) = 4\operatorname{rot}(\gamma)$,
     even length $\ge 4$, and every 4-cycle is purely monochromatic), `sq_total_winding`
     ($\sum_\gamma \operatorname{rot}(\gamma) = A_B - A_W$), and `sq_ergodic_parity_obstruction`.
   - **Theorem 1 ($\mathcal{G}_3$):** `tri_parity_law` ($A \equiv L \pmod 2$,
     $c \equiv A + I \equiv (A - L)/2 \pmod 2$), `tri_cycle_min_len` (every cycle has length $\ge 3$),
     and `tri_ergodic_parity_obstruction` ($c = 1 \implies A - L \equiv 2 \pmod 4$).
   - **Theorem 2 (Sharp Dual-Betti Topological Upper Bound, Both Grids, Arbitrary $h \ge 0$):**
     constructive spanning-tree proofs of `sq_dual_betti_bound` ($c + A \le I + 2$ and
     $2c + L \le 2A + 4$) and `tri_dual_betti_bound` ($c + A \le I + 2$ and $2c + L \le A + 4$),
     plus the dual-graph Euler formulation `dual_betti_euler_bound` ($I - A + 1 = V_{\mathrm{int}} + h - p$
     and $c \le 1 + V_{\mathrm{int}} + h - p$).

8. **`Billiards/GridBilliards/AllGeneraBounds.lean`** — **Theorem 3 (Universal All-Genera Sharp Area & Perimeter Bounds):**
   - **Square grid $\mathcal{G}_4$ (all $h \ge 0$):** `sq_universal_all_genera_bounds`
     ($L \ge 4c$ and $A \ge 3c - 2$), with kernel-verified sharpness witnesses (`sqUnitSquare_sharp`,
     `sqTwoByTwo_sharp`, `sqDiagPair_sharp`, and `sqThreeByThreeRing_sharp` at $h = 1$).
   - **Triangular grid $\mathcal{G}_3$ (all $h \ge 0$):** `tri_universal_all_genera_bounds`
     ($L \ge 3c$ and $A \ge 5c - 4$), with kernel-verified sharpness witnesses at $h = 0$
     (`triUnitTriangle_sharp`, `triUnitHexagon_sharp`) and at **$h = 1$** via the explicit
     36-triangle **Ring of 6 Unit Hexagons** (`ringOf6Hexagons_sharp`: $A = 36, I = 42, L = 24, c = 8$).

9. **`Billiards/GridBilliards/ZhuConjectures.lean`** — **Theorem 4 (Zhu Conjectures 4.3 & 4.4 + Infinite All-Genera Extremal Family):**
   - `zhu_conj_4_4_one_pane_reducible`: proves Zhu Conjecture 4.4 ($6c \le A + 6h + 6$) for all
     1-pane-reducible triangular-grid regions of arbitrary genus $h \ge 0$.
   - `zhu_conj_4_3_outer_one_pane_reducible`: proves Zhu Conjecture 4.3
     ($4c \le L_{\mathrm{out}} + 2 L_{\mathrm{in}} + 2$) for all outer-1-pane-reducible regions
     with hole perimeters $\ge 6$.
   - `ringChain` & `ringChain_simultaneous_equality`: explicit inductive chain of $h = n + 1$
     translated copies of `ringOf6Hexagons` glued along single outer panes, proving for every
     $h \ge 1$ that $A = 36h$, $I = 43h - 1$, $L_{\mathrm{out}} = 16h + 2$, $L_{\mathrm{in}} = 6h$,
     and $c = 7h + 1$, achieving **simultaneous exact equality** in Zhu Conjecture 4.3, Zhu
     Conjecture 4.4, and Theorem 2!

---

### Part III: Rational No-Slip Billiards (`Billiards/NoSlip/`)

10. **`Billiards/NoSlip/Rat.lean`** — Canonical reduced rational field `Q`, ordered-field lemmas,
    `Lean.Grind.Field Q` + `IsCharP Q 0`, and irrationality of $\sqrt{2}$ and $\sqrt{3}$
    (`Q.sq_ne_two`, `Q.sq_ne_three`).
11. **`Billiards/NoSlip/Mat3.lean`** — Polymorphic 9-field `Mat3 R` and `Vec3 R` with full ring,
    trace, determinant (`det_mul`, `det_outer_sub_id`), and rank-1 outer-product algebra.
12. **`Billiards/NoSlip/Collision.lean`** — **Theorem 1:**
    - Physical no-slip collision involution (`R_phys_sq`), determinant (`R_phys_det`), trace
      (`R_phys_tr`), kinetic energy conservation (`R_phys_energy`), two-wall determinant
      (`twoWall_det`), exact trace formula (`twoWall_tr`), and Cayley–Hamilton identity
      (`twoWall_cayley_hamilton`).
13. **`Billiards/NoSlip/ChebyshevNiven.lean`** — **Theorem 2 (Sharp Rational Crystallographic Collapse):**
    - Monic integer Chebyshev polynomials (`chebPoly_monic`), Rational Root Theorem for monic
      integer polynomials (`rational_root_monic`), Chebyshev trace identity (`twoWall_tr_pow`),
      distinct-wall non-triviality (`twoWall_ne_id`), exact order-2/3 characterizations
      (`twoWall_sq_eq_id_iff`, `twoWall_cube_eq_id_iff`), and complete classification eliminating
      $k = 4$, $k = 6$, and all $k \ge 4$ (`rational_crystallographic_collapse`), with corollaries
      `uniform_disk_strip_infinite_order`, `uniform_disk_corner_infinite_order`, and
      `wedge_120_no_rational_finite_order`.
14. **`Billiards/NoSlip/Strip.lean`** — **Theorem 3 (Universal Strip Conservation Law & Dichotomy):**
    - Universal $\gamma$-independent invariant $\mathcal{J} = x + \frac{W}{2v_y}(v_x + u)$
      (`stripInvariant_conserved`), energy conservation (`strip_energy_conserved`), sharp rational
      boundedness (`strip_boundedness`), and complete rational periodicity dichotomy
      (`strip_rational_periodicity_iff`: $\gamma \in \{1/3, 1, 3\}$ vs. no nonzero periodic orbits).
15. **`Billiards/NoSlip/SpatialSlope.lean`** — **Theorem 4 (Universal $(-1)^m$ Spatial Return Slope):**
    - 2D cross-product identity (`cross_dot_identity`), leg Jacobian simplification
      (`legSlopeRaw_eq_legSlope`), telescoping return slope (`cycle_return_slope_eq_neg_one_pow`),
      and automatic odd-cycle involution (`odd_cycle_affine_involution`).
16. **`Billiards/NoSlip/PolygonGroups.lean`** — **Theorem 5 (Rational Polygon Rigidity & Exact Finite Groups):**
    - Rectangle rational rigidity (`rectangle_group_finite_iff_one`) and exact 24-element group
      $G_{\mathrm{rect}}(1) \cong S_4$ (`rectGroup24_closed_and_profile`, order profile `(1, 9, 8, 6)`).
    - Exact quadratic field `QSqrt3` ($\mathbb{Q}(\sqrt{3})$), equilateral-triangle rational rigidity
      (`eq_triangle_rational_finite_iff`: $\gamma \in \{1/2, 2\}$), exact 4-element group
      $G_3(1/2) \cong V_4$ with $R_{240} R_{120} R_0 = I_3$ (`triGroup4_closed_and_word`), and exact
      24-element group $G_3(2) \cong S_4$ (`triGroup24_closed_and_profile`, order profile `(1, 9, 8, 6)`).

---

### Part IV: Generalized Convex Stadia (`Billiards/Stadia/`)

17. **`Billiards/Stadia/Monodromy.lean`** — **Theorem 1 (Universal Symmetric $2 \times 2$ Wavefront Monodromy Factorization):**
    - Exact $2 \times 2$ rational matrix algebra `Mat2Q`, `reflMat`, `flightMat`, unit determinants
      (`reflMat_det`, `flightMat_det`, `mul_det`), flat-wall unfolding (`reflMat_zero_comm_flight`).
    - General half-period trace (`half_period_trace_general`), exact bilinear factorizations
      (`half_period_trace_factor_eq_c`, `half_period_trace_factor_eq_L`), full-period trace
      (`full_period_trace_sq`), and exact ellipticity equivalence (`elliptic_iff_box_hyperbola`).
18. **`Billiards/Stadia/ApexFamily.lean`** — **Theorem 2 (Infinite Apex-to-Apex Orbit Family $\mathcal{A}_k$):**
    - Exact rational half-trace `apexHalfTrace`, linear ellipticity criterion (`apex_elliptic_iff`),
      strict nesting $\mathcal{E}_{k+1} \subsetneq \mathcal{E}_k$ (`apex_strict_nesting`,
      `apex_strict_nesting_witness` via $E(3/5, 1/2)$), higher-period discriminant bound
      $2 k \kappa_0 < 1$ (`apex_higher_period_necessary`), and exact $k = 0$ windows for oblate
      elliptical and $C^2$ algebraic stadia (`apex_k0_oblate_iff`, `apex_k0_Cp_iff`,
      `apex_k0_Cp_circular`).
19. **`Billiards/Stadia/BirkhoffTwist.lean`** — **Theorem 3 (Global Non-Degenerate Birkhoff KAM Twist $\tau_1 > 0$):**
    - Exact curvature-derivative equivalence (`birkhoffTwist_curvature_equiv`) and global strict
      positivity across the entire linear-ellipticity region of oblate elliptical stadia
      (`birkhoff_twist_pos_oblate`, with exact piecewise-sharp lower bounds using `Q.sq_ne_three`)
      and $C^2$ algebraic stadia $C_p(a, h)$ (`birkhoff_twist_pos_Cp`).
20. **`Billiards/Stadia/Rectangle.lean`** — **Theorem 4 (Period-4 Cap-Only Rectangles in $S_p(a, h)$):**
    - Universal hyperbolicity for elliptical ($p = 2$, `rect_hyperbolic_ellipse`) and superelliptical
      ($p > 2$, `rect_hyperbolic_superelliptical`) stadia, degenerate $1{:}2$ parabolic line at
      $p = 3/2, a = 1$ (`rect_parabolic_line_p32`), and exact sub-elliptical elliptic pockets
      (`rect_elliptic_lower_pocket` for $1 < p < 3/2$ and `rect_elliptic_upper_pocket` for $3/2 < p < 2$).
21. **`Billiards/Stadia/DonnayCollapse.lean`** — **Theorem 5 (Generalized Donnay Threshold & Universal $C^2$ Collapse):**
    - Exact generalized Donnay law $\Phi_{Q_p}(0) < 2 \iff 4 < p a^2$ (`donnay_threshold_Qp`,
      recovering `donnay_threshold_ellipse` at $p = 2$ and `donnay_threshold_Q4` at $p = 4$).
    - Strict denominator positivity on $[0, 1]$ (`phiCpDenom_pos`) and universal $C^2$ collapse
      endpoints $\Phi_{C_p}(0) = 0, \Phi_{C_p}(1) = 4$ for all $p \ge 3, a > 0$
      (`donnay_collapse_Cp_endpoints`).

---

## Verification

Requires only Lean 4 (`leanprover/lean4:v4.23.0`) with **zero external dependencies** (no Mathlib):

```bash
lake build
lake env lean Statements.lean
```

Every theorem in `Statements.lean` passes with **0 errors, 0 warnings, 0 `sorry`s, 0 `native_decide`**,
and depends exclusively on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
