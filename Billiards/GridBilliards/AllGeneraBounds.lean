/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.GridBilliards.ParityAndTopology

/-!
# Grid-Polygon Billiards: Theorem 3 (Universal All-Genera Sharp Area & Perimeter Bounds)

Zero-dependency Lean 4 (`v4.23.0`) proofs of:
1. **Theorem 3 ($\mathcal{G}_4$, All Genera $h \ge 0$):**
   - `sq_perim_ge_4c`: `L(P) ≥ 4 * c(P)` for every `SqAssembly`.
   - `sq_area_ge_3c_sub_2`: `A(P) ≥ 3 * c(P) - 2` (`3 * c(P) ≤ A(P) + 2`) for every connected `SqAssembly`.
   - Sharpness witnesses: $1 \times 1$ square (`A = 1, L = 4, c = 1`), $2 \times 2$ square
     (`A = 4, L = 8, c = 2`), diagonal pair of $2 \times 2$ squares (`A = 7, L = 12, c = 3`),
     and the $3 \times 3$ ring with $h = 1$ (`A = 8, I = 8, L = 16, c = 2`, sharp for Theorem 2).
2. **Theorem 3 ($\mathcal{G}_3$, All Genera $h \ge 0$):**
   - `tri_perim_ge_3c`: `L(P) ≥ 3 * c(P)` for every `TriAssembly`.
   - `tri_area_ge_5c_sub_4`: `A(P) ≥ 5 * c(P) - 4` (`5 * c(P) ≤ A(P) + 4`) for every connected `TriAssembly`.
   - Sharpness witnesses:
     - $h = 0$: Unit triangle (`A = 1, L = 3, c = 1`) and Unit hexagon (`A = 6, L = 6, c = 2`).
     - $h = 1$: Explicit **Ring of 6 Unit Hexagons** (`ringOf6Hexagons`, `A = 36, I = 42, L = 24, c = 8`,
       all eight cycles of length 3), kernel-verified directly with zero `native_decide`!
-/

namespace Billiards.GridBilliards

/-! ## Section 1: Theorem 3 — Universal All-Genera Bounds (Both Grids) -/

/-- **Theorem 3 ($\mathcal{G}_4$ Perimeter Bound, All $h \ge 0$):**
    Every square-grid assembly `P` satisfies `L(P) ≥ 4 * c(P)`. -/
theorem sq_perim_ge_4c (P : SqAssembly) :
    4 * P.cycleCount ≤ P.perim := by
  have hCs := FinPerm.cycleDecomp_isCycleDecomp P.billiardPerm
  exact FinPerm.mul_cycleCount_le_dom_length P.billiardPerm 4
    (fun γ hγ => (sq_cycle_winding_and_len P (hCs.all_cycles γ hγ)).2.2.1)

/-- **Theorem 3 ($\mathcal{G}_4$ Area Bound, All $h \ge 0$):**
    Every connected square-grid assembly `P` of arbitrary genus `h ≥ 0` satisfies
    `A(P) ≥ 3 * c(P) - 2` (equivalently `3 * c(P) ≤ A(P) + 2`). -/
theorem sq_area_ge_3c_sub_2 (P : SqAssembly) (hconn : P.IsConnected) :
    3 * P.cycleCount ≤ P.area + 2 := by
  have hL := sq_perim_ge_4c P
  have hB := (sq_dual_betti_bound P hconn).2
  omega

/-- **Theorem 3 ($\mathcal{G}_4$ Combined All-Genera Universal Bounds).** -/
theorem sq_universal_all_genera_bounds (P : SqAssembly) (hconn : P.IsConnected) :
    4 * P.cycleCount ≤ P.perim ∧ 3 * P.cycleCount ≤ P.area + 2 :=
  ⟨sq_perim_ge_4c P, sq_area_ge_3c_sub_2 P hconn⟩

/-- **Theorem 3 ($\mathcal{G}_3$ Perimeter Bound, All $h \ge 0$):**
    Every triangular-grid assembly `P` satisfies `L(P) ≥ 3 * c(P)`. -/
theorem tri_perim_ge_3c (P : TriAssembly) :
    3 * P.cycleCount ≤ P.perim := by
  have hCs := FinPerm.cycleDecomp_isCycleDecomp P.billiardPerm
  exact FinPerm.mul_cycleCount_le_dom_length P.billiardPerm 3
    (fun γ hγ => tri_cycle_min_len P (hCs.all_cycles γ hγ))

/-- **Theorem 3 ($\mathcal{G}_3$ Area Bound, All $h \ge 0$):**
    Every connected triangular-grid assembly `P` of arbitrary genus `h ≥ 0` satisfies
    `A(P) ≥ 5 * c(P) - 4` (equivalently `5 * c(P) ≤ A(P) + 4`). -/
theorem tri_area_ge_5c_sub_4 (P : TriAssembly) (hconn : P.IsConnected) :
    5 * P.cycleCount ≤ P.area + 4 := by
  have hL := tri_perim_ge_3c P
  have hB := (tri_dual_betti_bound P hconn).2
  omega

/-- **Theorem 3 ($\mathcal{G}_3$ Combined All-Genera Universal Bounds).** -/
theorem tri_universal_all_genera_bounds (P : TriAssembly) (hconn : P.IsConnected) :
    3 * P.cycleCount ≤ P.perim ∧ 5 * P.cycleCount ≤ P.area + 4 :=
  ⟨tri_perim_ge_3c P, tri_area_ge_5c_sub_4 P hconn⟩

/-! ## Section 2: Concrete Kernel-Verified Sharpness Witnesses ($\mathcal{G}_4$ & $\mathcal{G}_3$) -/

/-- Collect all internal edges between adjacent cells of a square-grid cell list. -/
def sqInternalEdges (cells : List SqCell) : List SqEdge :=
  (cells.flatMap (fun c => [⟨c.1, c.2, true⟩, ⟨c.1, c.2, false⟩])).filter
    (fun e => decide (e.pane1.1 ∈ cells ∧ e.pane2.1 ∈ cells))

/-- Collect all internal edges between adjacent cells of a triangular-grid cell list. -/
def triInternalEdges (cells : List TriCell) : List TriEdge :=
  (cells.flatMap (fun c =>
    if c.2.2 = false then [⟨c.1, c.2.1, 0⟩, ⟨c.1, c.2.1, 1⟩, ⟨c.1, c.2.1, 2⟩] else [])).filter
    (fun e => decide (e.pane1.1 ∈ cells ∧ e.pane2.1 ∈ cells))

/-! ### Square-Grid Sharpness Witnesses -/

/-- Unit $1 \times 1$ square (`A = 1, I = 0, L = 4, c = 1`). -/
def sqUnitSquare : SqAssembly where
  cells := [(0, 0)]
  cells_nodup := by decide
  glued := []
  glued_nodup := by decide
  glued_valid := by decide

theorem sqUnitSquare_sharp :
    sqUnitSquare.area = 1 ∧
    sqUnitSquare.internal = 0 ∧
    sqUnitSquare.perim = 4 ∧
    sqUnitSquare.cycleCount = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- $2 \times 2$ square (`A = 4, I = 4, L = 8, c = 2`). -/
def sqTwoByTwoCells : List SqCell := [(0, 0), (1, 0), (0, 1), (1, 1)]

def sqTwoByTwo : SqAssembly where
  cells := sqTwoByTwoCells
  cells_nodup := by decide
  glued := sqInternalEdges sqTwoByTwoCells
  glued_nodup := by decide
  glued_valid := by decide

theorem sqTwoByTwo_sharp :
    sqTwoByTwo.area = 4 ∧
    sqTwoByTwo.internal = 4 ∧
    sqTwoByTwo.perim = 8 ∧
    sqTwoByTwo.cycleCount = 2 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Straight diagonal pair of two overlapping $2 \times 2$ squares (`A = 7, I = 8, L = 12, c = 3`). -/
def sqDiagPairCells : List SqCell :=
  [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (2, 2)]

def sqDiagPair : SqAssembly where
  cells := sqDiagPairCells
  cells_nodup := by decide
  glued := sqInternalEdges sqDiagPairCells
  glued_nodup := by decide
  glued_valid := by decide

theorem sqDiagPair_sharp :
    sqDiagPair.area = 7 ∧
    sqDiagPair.internal = 8 ∧
    sqDiagPair.perim = 12 ∧
    sqDiagPair.cycleCount = 3 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- $3 \times 3$ square ring with a central $1 \times 1$ hole (`h = 1, A = 8, I = 8, L = 16, c = 2`).
    Achieves exact equality in Theorem 2 (`c = I - A + 2 = 2`) at genus `h = 1`. -/
def sqThreeByThreeRingCells : List SqCell :=
  [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2), (0, 1)]

def sqThreeByThreeRing : SqAssembly where
  cells := sqThreeByThreeRingCells
  cells_nodup := by decide
  glued := sqInternalEdges sqThreeByThreeRingCells
  glued_nodup := by decide
  glued_valid := by decide

theorem sqThreeByThreeRing_sharp :
    sqThreeByThreeRing.area = 8 ∧
    sqThreeByThreeRing.internal = 8 ∧
    sqThreeByThreeRing.perim = 16 ∧
    sqThreeByThreeRing.cycleCount = 2 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ### Triangular-Grid Sharpness Witnesses ($h = 0$ and $h = 1$) -/

/-- Unit upward triangle (`h = 0, A = 1, I = 0, L = 3, c = 1`). -/
def triUnitTriangle : TriAssembly where
  cells := [(0, 0, false)]
  cells_nodup := by decide
  glued := []
  glued_nodup := by decide
  glued_valid := by decide

theorem triUnitTriangle_sharp :
    triUnitTriangle.area = 1 ∧
    triUnitTriangle.internal = 0 ∧
    triUnitTriangle.perim = 3 ∧
    triUnitTriangle.cycleCount = 1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The 6 unit triangles forming the unit hexagon centered at lattice vertex `(u, v)`. -/
def unitHexCells (u v : Int) : List TriCell :=
  [ (u, v, false),
    (u - 1, v, false),
    (u, v - 1, false),
    (u - 1, v - 1, true),
    (u, v - 1, true),
    (u - 1, v, true) ]

/-- Unit hexagon centered at `(0, 0)` (`h = 0, A = 6, I = 6, L = 6, c = 2`). -/
def triUnitHexagon : TriAssembly where
  cells := unitHexCells 0 0
  cells_nodup := by decide
  glued := triInternalEdges (unitHexCells 0 0)
  glued_nodup := by decide
  glued_valid := by decide

theorem triUnitHexagon_sharp :
    triUnitHexagon.area = 6 ∧
    triUnitHexagon.internal = 6 ∧
    triUnitHexagon.perim = 6 ∧
    triUnitHexagon.cycleCount = 2 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- The 36 unit triangles forming the **Ring of 6 Unit Hexagons** surrounding the
    central unit-hexagon hole at `(0, 0)`.
    Hexagon centers: `(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)`. -/
def ringOf6HexCells : List TriCell :=
  unitHexCells 1 1 ++
  unitHexCells (-1) 2 ++
  unitHexCells (-2) 1 ++
  unitHexCells (-1) (-1) ++
  unitHexCells 1 (-2) ++
  unitHexCells 2 (-1)

/-- The **Ring of 6 Unit Hexagons** (`h = 1, A = 36, I = 42, L = 24, c = 8`). -/
def ringOf6Hexagons : TriAssembly where
  cells := ringOf6HexCells
  cells_nodup := by decide
  glued := triInternalEdges ringOf6HexCells
  glued_nodup := by decide
  glued_valid := by decide

/-- **Kernel-Verified $h = 1$ Sharpness Witness (`ringOf6Hexagons`):**
    The Ring of 6 Unit Hexagons has `A = 36`, `I = 42`, `L = 24`, and `c = 8` (all eight
    cycles of length 3), achieving simultaneous exact equality in:
    - Theorem 2: `c = I - A + 2` (`8 = 42 - 36 + 2`),
    - Theorem 3: `L = 3c` (`24 = 24`) and `A = 5c - 4` (`36 = 36`),
    - Zhu Conjecture 4.3 (`L_out = 18, L_in = 6`): `4c = L_out + 2 L_in + 2` (`32 = 32`),
    - Zhu Conjecture 4.4 (`h = 1`): `6c = A + 6h + 6` (`48 = 48`). -/
theorem ringOf6Hexagons_sharp :
    ringOf6Hexagons.area = 36 ∧
    ringOf6Hexagons.internal = 42 ∧
    ringOf6Hexagons.perim = 24 ∧
    ringOf6Hexagons.cycleCount = 8 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end Billiards.GridBilliards
