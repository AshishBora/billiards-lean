# `billiards-lean`

Zero-dependency Lean 4 (`v4.23.0`) formalization of two combinatorial billiards theories:

- **Part I — Toric Combinatorial Refraction Billiards** (`Billiards/ToricRefraction/`): complete
  resolution and disproofs of open conjectures on ensnaring and revolutionary toric refraction graphs
  (including the 7-vertex spider tree $S(2,2,2)$ disproof of Conjecture 9.1 and the $K_m - e$
  characterization & disproof of Conjecture 8.3).
- **Part II — Grid-Polygon Billiards with Holes** (`Billiards/GridBilliards/`): exact parity and
  winding laws, sharp dual-Betti topological upper bounds, universal all-genera area and perimeter
  bounds on both the square grid $\mathcal{G}_4$ and equilateral triangular grid $\mathcal{G}_3$,
  and partial resolution + infinite all-genera simultaneous equality family for Zhu's Conjectures
  4.3 and 4.4.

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

## Verification

Requires only Lean 4 (`leanprover/lean4:v4.23.0`) with **zero external dependencies** (no Mathlib):

```bash
lake build
lake env lean Statements.lean
```

Every theorem in `Statements.lean` passes with **0 errors, 0 warnings, 0 `sorry`s, 0 `native_decide`**,
and depends exclusively on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
