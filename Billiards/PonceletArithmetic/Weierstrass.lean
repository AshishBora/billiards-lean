/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Split Weierstrass Elliptic Curves over `Q`

Zero-dependency formalization of elliptic curves over `Q` with full `Q`-rational 2-torsion,
represented in split form:
$$V^2 = (U - e_1)(U - e_2)(U - e_3)$$
with pairwise distinct roots `e1, e2, e3 : Q`.

Provides:
- `SplitCurve`: curve parameters with pairwise distinct roots;
- `Point C`: rational points `O` and `affine x y h_on`;
- Exact chord-and-tangent arithmetic: `neg`, `double`, `add`, and binary scalar multiplication `smul`;
- Full `Q`-rational 2-torsion points `T1`, `T2`, `T3` with proofs that they are pairwise distinct
  and satisfy `double T_i = O`;
- Exact algebraic doubling-to-2-torsion criteria (`double_eq_T1_iff`, `double_eq_T2_iff`,
  `double_eq_T3_iff`) and collinearity criteria for `3 * P = O` and `3 * P = T_i`.
-/

namespace Billiards.PonceletArithmetic

open Billiards.NoSlip

/-- An elliptic curve over `Q` with full `Q`-rational 2-torsion:
`V^2 = (U - e1) * (U - e2) * (U - e3)` with pairwise distinct roots. -/
structure SplitCurve where
  e1 : Q
  e2 : Q
  e3 : Q
  h12 : e1 ≠ e2
  h13 : e1 ≠ e3
  h23 : e2 ≠ e3

namespace SplitCurve

/-- Right-hand side cubic `(x - e1)(x - e2)(x - e3)`. -/
def rhs (C : SplitCurve) (x : Q) : Q :=
  (x - C.e1) * (x - C.e2) * (x - C.e3)

/-- Derivative of `rhs` with respect to `x`. -/
def deriv (C : SplitCurve) (x : Q) : Q :=
  (x - C.e2) * (x - C.e3) + (x - C.e1) * (x - C.e3) + (x - C.e1) * (x - C.e2)

/-- Sum of the three roots `e1 + e2 + e3` (equals `-a2` in `x^3 + a2 x^2 + a1 x + a0`). -/
def rootSum (C : SplitCurve) : Q :=
  C.e1 + C.e2 + C.e3

theorem rhs_e1 (C : SplitCurve) : C.rhs C.e1 = 0 := by
  simp only [rhs]; grind

theorem rhs_e2 (C : SplitCurve) : C.rhs C.e2 = 0 := by
  simp only [rhs]; grind

theorem rhs_e3 (C : SplitCurve) : C.rhs C.e3 = 0 := by
  simp only [rhs]; grind

/-- A `Q`-rational point on `C`: either the point at infinity `O` or an affine point `(x, y)`. -/
inductive Point (C : SplitCurve) where
  | O : Point C
  | affine (x y : Q) (h_on : y * y = C.rhs x) : Point C

namespace Point

variable {C : SplitCurve}

theorem affine_inj {x1 y1 x2 y2 : Q} {h1 : y1 * y1 = C.rhs x1} {h2 : y2 * y2 = C.rhs x2}
    (hx : x1 = x2) (hy : y1 = y2) :
    Point.affine x1 y1 h1 = Point.affine x2 y2 h2 := by
  subst hx; subst hy; rfl

instance : DecidableEq (Point C) := fun P Q =>
  match P, Q with
  | .O, .O => isTrue rfl
  | .O, .affine _ _ _ => isFalse (by intro h; cases h)
  | .affine _ _ _, .O => isFalse (by intro h; cases h)
  | .affine x1 y1 h1, .affine x2 y2 h2 =>
    if h : x1 = x2 ∧ y1 = y2 then
      isTrue (affine_inj h.1 h.2)
    else
      isFalse (fun heq => by cases heq; exact h ⟨rfl, rfl⟩)

/-- The three `Q`-rational 2-torsion points `T1 = (e1, 0)`, `T2 = (e2, 0)`, `T3 = (e3, 0)`. -/
def T1 (C : SplitCurve) : Point C := .affine C.e1 0 (by rw [C.rhs_e1]; decide)
def T2 (C : SplitCurve) : Point C := .affine C.e2 0 (by rw [C.rhs_e2]; decide)
def T3 (C : SplitCurve) : Point C := .affine C.e3 0 (by rw [C.rhs_e3]; decide)

theorem T1_ne_O (C : SplitCurve) : T1 C ≠ .O := by intro h; cases h
theorem T2_ne_O (C : SplitCurve) : T2 C ≠ .O := by intro h; cases h
theorem T3_ne_O (C : SplitCurve) : T3 C ≠ .O := by intro h; cases h

theorem T1_ne_T2 (C : SplitCurve) : T1 C ≠ T2 C := by
  intro h; simp only [T1, T2] at h; injection h with hx _; exact C.h12 hx

theorem T1_ne_T3 (C : SplitCurve) : T1 C ≠ T3 C := by
  intro h; simp only [T1, T3] at h; injection h with hx _; exact C.h13 hx

theorem T2_ne_T3 (C : SplitCurve) : T2 C ≠ T3 C := by
  intro h; simp only [T2, T3] at h; injection h with hx _; exact C.h23 hx

/-- Negation on `Point C`: `-(x, y) = (x, -y)`. -/
def neg : Point C → Point C
  | .O => .O
  | .affine x y h => .affine x (-y) (by rw [Q.neg_mul_neg]; exact h)

theorem neg_neg (P : Point C) : neg (neg P) = P := by
  cases P with
  | O => rfl
  | affine x y h => exact affine_inj rfl (Q.neg_neg y)

theorem neg_T1 (C : SplitCurve) : neg (T1 C) = T1 C :=
  affine_inj rfl (by decide)

theorem neg_T2 (C : SplitCurve) : neg (T2 C) = T2 C :=
  affine_inj rfl (by decide)

theorem neg_T3 (C : SplitCurve) : neg (T3 C) = T3 C :=
  affine_inj rfl (by decide)

/-- Algebraic verification that the tangent doubling formula lands on `C`. -/
private theorem double_on_curve {x y : Q} (h_on : y * y = C.rhs x) (hy : y ≠ 0) :
    let m := C.deriv x / (2 * y)
    let x3 := m * m + C.rootSum - 2 * x
    let y3 := m * (x - x3) - y
    y3 * y3 = C.rhs x3 := by
  intro m x3 y3
  have h2y : (2 : Q) * y ≠ 0 := by
    intro h
    rcases Q.mul_eq_zero.mp h with h2 | hy0
    · exact absurd h2 (by decide)
    · exact hy hy0
  have hm : m * (2 * y) = C.deriv x := Q.div_mul_cancel h2y
  have hx3 : x3 = m * m + C.rootSum - 2 * x := rfl
  have hy3 : y3 = m * (x - x3) - y := rfl
  simp only [rhs, deriv, rootSum] at h_on hm hx3 ⊢
  grind

/-- Point doubling `2 * P` via the exact tangent formula. -/
def double : Point C → Point C
  | .O => .O
  | .affine x y h_on =>
    if hy : y = 0 then .O
    else
      let m := C.deriv x / (2 * y)
      let x3 := m * m + C.rootSum - 2 * x
      let y3 := m * (x - x3) - y
      .affine x3 y3 (double_on_curve h_on hy)

theorem double_O (C : SplitCurve) : double (.O : Point C) = .O := rfl

theorem double_T1 (C : SplitCurve) : double (T1 C) = .O := by
  simp [T1, double]

theorem double_T2 (C : SplitCurve) : double (T2 C) = .O := by
  simp [T2, double]

theorem double_T3 (C : SplitCurve) : double (T3 C) = .O := by
  simp [T3, double]

/-- Algebraic verification that the chord addition formula lands on `C`. -/
private theorem chord_on_curve {x1 y1 x2 y2 : Q}
    (h1 : y1 * y1 = C.rhs x1) (h2 : y2 * y2 = C.rhs x2) (hx : x1 ≠ x2) :
    let m := (y2 - y1) / (x2 - x1)
    let x3 := m * m + C.rootSum - x1 - x2
    let y3 := m * (x1 - x3) - y1
    y3 * y3 = C.rhs x3 := by
  intro m x3 y3
  have hdx : x2 - x1 ≠ 0 := by
    intro h
    exact hx (Q.sub_eq_zero.mp h).symm
  have hm : m * (x2 - x1) = y2 - y1 := Q.div_mul_cancel hdx
  have hx3 : x3 = m * m + C.rootSum - x1 - x2 := rfl
  have hy3 : y3 = m * (x1 - x3) - y1 := rfl
  simp only [rhs, rootSum] at h1 h2 hx3 ⊢
  grind

/-- Exact chord-and-tangent addition `P + Q` on `Point C`. -/
def add : Point C → Point C → Point C
  | .O, P => P
  | P, .O => P
  | .affine x1 y1 h1, .affine x2 y2 h2 =>
    if hx : x1 = x2 then
      if y1 = y2 then double (.affine x1 y1 h1)
      else .O
    else
      let m := (y2 - y1) / (x2 - x1)
      let x3 := m * m + C.rootSum - x1 - x2
      let y3 := m * (x1 - x3) - y1
      .affine x3 y3 (chord_on_curve h1 h2 hx)

theorem add_O_left (P : Point C) : add .O P = P := by
  cases P <;> rfl

theorem add_O_right (P : Point C) : add P .O = P := by
  cases P <;> rfl

theorem add_self (P : Point C) : add P P = double P := by
  cases P with
  | O => rfl
  | affine x y h => simp [add]

theorem add_neg_self (P : Point C) : add P (neg P) = .O := by
  cases P with
  | O => rfl
  | affine x y h =>
    simp only [neg, add, ↓reduceDIte]
    split
    · rename_i hy
      have hy0 : y = 0 := by
        have h2y : (2 : Q) * y = 0 := by grind
        rcases Q.mul_eq_zero.mp h2y with h2 | hy0
        · exact absurd h2 (by decide)
        · exact hy0
      simp [double, hy0]
    · rfl

/-- Binary scalar multiplication `n • P` on `Point C` (so `2 • P = double P`,
`3 • P = add (double P) P`, `4 • P = double (double P)`). -/
def smul : Nat → Point C → Point C
  | 0, _ => .O
  | 1, P => P
  | n + 2, P =>
    let half := smul ((n + 2) / 2) P
    if (n + 2) % 2 = 0 then double half
    else add (double half) P
termination_by n _ => n

theorem smul_zero (P : Point C) : smul 0 P = .O := by simp [smul]
theorem smul_one (P : Point C) : smul 1 P = P := by simp [smul]
theorem smul_two (P : Point C) : smul 2 P = double P := by simp [smul]
theorem smul_three (P : Point C) : smul 3 P = add (double P) P := by simp [smul]
theorem smul_four (P : Point C) : smul 4 P = double (double P) := by simp [smul]
theorem smul_six (P : Point C) : smul 6 P = double (smul 3 P) := by simp [smul]
theorem smul_eight (P : Point C) : smul 8 P = double (smul 4 P) := by simp [smul]

theorem smul_two_T1 (C : SplitCurve) : smul 2 (T1 C) = .O := by
  rw [smul_two, double_T1]

theorem smul_two_T2 (C : SplitCurve) : smul 2 (T2 C) = .O := by
  rw [smul_two, double_T2]

theorem smul_two_T3 (C : SplitCurve) : smul 2 (T3 C) = .O := by
  rw [smul_two, double_T3]

-- ============================================================================
-- Exact Doubling-Coordinate Identities & 2-Torsion Target Criteria
-- ============================================================================

/-- Universal doubling coordinate shift relative to `e1`:
`x(2P) - e1 = ((x - e1)^2 - (e1 - e2)(e1 - e3))^2 / (4 y^2)`. -/
theorem double_x_sub_e1 {x y : Q} (h_on : y * y = C.rhs x) (hy : y ≠ 0) :
    let m := C.deriv x / (2 * y)
    let x3 := m * m + C.rootSum - 2 * x
    x3 - C.e1 =
      (((x - C.e1) * (x - C.e1) - (C.e1 - C.e2) * (C.e1 - C.e3)) *
       ((x - C.e1) * (x - C.e1) - (C.e1 - C.e2) * (C.e1 - C.e3))) / (4 * (y * y)) := by
  simp only [rhs, deriv, rootSum] at h_on ⊢
  have h2y : (2 : Q) * y ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h2 | hy0
    · exact absurd h2 (by decide)
    · exact hy hy0
  have h4y2 : (4 : Q) * (y * y) ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h4 | hy2
    · exact absurd h4 (by decide)
    · rcases Q.mul_eq_zero.mp hy2 with hy0 | hy0 <;> exact hy hy0
  grind

/-- Universal doubling coordinate shift relative to `e2`:
`x(2P) - e2 = ((x - e2)^2 - (e2 - e1)(e2 - e3))^2 / (4 y^2)`. -/
theorem double_x_sub_e2 {x y : Q} (h_on : y * y = C.rhs x) (hy : y ≠ 0) :
    let m := C.deriv x / (2 * y)
    let x3 := m * m + C.rootSum - 2 * x
    x3 - C.e2 =
      (((x - C.e2) * (x - C.e2) - (C.e2 - C.e1) * (C.e2 - C.e3)) *
       ((x - C.e2) * (x - C.e2) - (C.e2 - C.e1) * (C.e2 - C.e3))) / (4 * (y * y)) := by
  simp only [rhs, deriv, rootSum] at h_on ⊢
  have h2y : (2 : Q) * y ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h2 | hy0
    · exact absurd h2 (by decide)
    · exact hy hy0
  have h4y2 : (4 : Q) * (y * y) ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h4 | hy2
    · exact absurd h4 (by decide)
    · rcases Q.mul_eq_zero.mp hy2 with hy0 | hy0 <;> exact hy hy0
  grind

/-- Universal doubling coordinate shift relative to `e3`:
`x(2P) - e3 = ((x - e3)^2 - (e3 - e1)(e3 - e2))^2 / (4 y^2)`. -/
theorem double_x_sub_e3 {x y : Q} (h_on : y * y = C.rhs x) (hy : y ≠ 0) :
    let m := C.deriv x / (2 * y)
    let x3 := m * m + C.rootSum - 2 * x
    x3 - C.e3 =
      (((x - C.e3) * (x - C.e3) - (C.e3 - C.e1) * (C.e3 - C.e2)) *
       ((x - C.e3) * (x - C.e3) - (C.e3 - C.e1) * (C.e3 - C.e2))) / (4 * (y * y)) := by
  simp only [rhs, deriv, rootSum] at h_on ⊢
  have h2y : (2 : Q) * y ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h2 | hy0
    · exact absurd h2 (by decide)
    · exact hy hy0
  have h4y2 : (4 : Q) * (y * y) ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h4 | hy2
    · exact absurd h4 (by decide)
    · rcases Q.mul_eq_zero.mp hy2 with hy0 | hy0 <;> exact hy hy0
  grind

/-- Helper: if `y * y = 0` in `Q`, then `y = 0`. -/
private theorem eq_zero_of_mul_self_eq_zero {y : Q} (h : y * y = 0) : y = 0 := by
  rcases Q.mul_eq_zero.mp h with h0 | h0 <;> exact h0

/-- Exact criterion for `double P = T1`. -/
theorem double_eq_T1_iff {x y : Q} (h_on : y * y = C.rhs x) (hy : y ≠ 0) :
    double (Point.affine x y h_on) = T1 C ↔
      (x - C.e1) * (x - C.e1) = (C.e1 - C.e2) * (C.e1 - C.e3) := by
  simp only [double, hy, ↓reduceDIte, T1]
  have hx := double_x_sub_e1 h_on hy
  dsimp only at hx
  have h4y2 : (4 : Q) * (y * y) ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h4 | hy2
    · exact absurd h4 (by decide)
    · exact hy (eq_zero_of_mul_self_eq_zero hy2)
  constructor
  · intro heq
    injection heq with hx3 _
    rw [hx3, Q.sub_self] at hx
    have hnum : ((x - C.e1) * (x - C.e1) - (C.e1 - C.e2) * (C.e1 - C.e3)) *
        ((x - C.e1) * (x - C.e1) - (C.e1 - C.e2) * (C.e1 - C.e3)) = 0 := by
      have hmul := congrArg (fun z => z * (4 * (y * y))) hx.symm
      dsimp at hmul
      rw [Q.div_mul_cancel h4y2, Q.zero_mul] at hmul
      exact hmul
    exact Q.sub_eq_zero.mp (eq_zero_of_mul_self_eq_zero hnum)
  · intro hsq
    have hx3 : (C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x = C.e1 := by
      have hsub : (x - C.e1) * (x - C.e1) - (C.e1 - C.e2) * (C.e1 - C.e3) = 0 :=
        Q.sub_eq_zero.mpr hsq
      rw [hsub, Q.zero_mul, Q.zero_div] at hx
      exact Q.sub_eq_zero.mp hx
    have hy3 : (C.deriv x / (2 * y)) *
        (x - ((C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x)) - y = 0 := by
      have hon3 := double_on_curve h_on hy
      dsimp at hon3
      have h0 : C.rhs ((C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x) = 0 := by
        rw [hx3, C.rhs_e1]
      rw [h0] at hon3
      exact eq_zero_of_mul_self_eq_zero hon3
    exact affine_inj hx3 hy3

/-- Exact criterion for `double P = T2`. -/
theorem double_eq_T2_iff {x y : Q} (h_on : y * y = C.rhs x) (hy : y ≠ 0) :
    double (Point.affine x y h_on) = T2 C ↔
      (x - C.e2) * (x - C.e2) = (C.e2 - C.e1) * (C.e2 - C.e3) := by
  simp only [double, hy, ↓reduceDIte, T2]
  have hx := double_x_sub_e2 h_on hy
  dsimp only at hx
  have h4y2 : (4 : Q) * (y * y) ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h4 | hy2
    · exact absurd h4 (by decide)
    · exact hy (eq_zero_of_mul_self_eq_zero hy2)
  constructor
  · intro heq
    injection heq with hx3 _
    rw [hx3, Q.sub_self] at hx
    have hnum : ((x - C.e2) * (x - C.e2) - (C.e2 - C.e1) * (C.e2 - C.e3)) *
        ((x - C.e2) * (x - C.e2) - (C.e2 - C.e1) * (C.e2 - C.e3)) = 0 := by
      have hmul := congrArg (fun z => z * (4 * (y * y))) hx.symm
      dsimp at hmul
      rw [Q.div_mul_cancel h4y2, Q.zero_mul] at hmul
      exact hmul
    exact Q.sub_eq_zero.mp (eq_zero_of_mul_self_eq_zero hnum)
  · intro hsq
    have hx3 : (C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x = C.e2 := by
      have hsub : (x - C.e2) * (x - C.e2) - (C.e2 - C.e1) * (C.e2 - C.e3) = 0 :=
        Q.sub_eq_zero.mpr hsq
      rw [hsub, Q.zero_mul, Q.zero_div] at hx
      exact Q.sub_eq_zero.mp hx
    have hy3 : (C.deriv x / (2 * y)) *
        (x - ((C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x)) - y = 0 := by
      have hon3 := double_on_curve h_on hy
      dsimp at hon3
      have h0 : C.rhs ((C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x) = 0 := by
        rw [hx3, C.rhs_e2]
      rw [h0] at hon3
      exact eq_zero_of_mul_self_eq_zero hon3
    exact affine_inj hx3 hy3

/-- Exact criterion for `double P = T3`. -/
theorem double_eq_T3_iff {x y : Q} (h_on : y * y = C.rhs x) (hy : y ≠ 0) :
    double (Point.affine x y h_on) = T3 C ↔
      (x - C.e3) * (x - C.e3) = (C.e3 - C.e1) * (C.e3 - C.e2) := by
  simp only [double, hy, ↓reduceDIte, T3]
  have hx := double_x_sub_e3 h_on hy
  dsimp only at hx
  have h4y2 : (4 : Q) * (y * y) ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h4 | hy2
    · exact absurd h4 (by decide)
    · exact hy (eq_zero_of_mul_self_eq_zero hy2)
  constructor
  · intro heq
    injection heq with hx3 _
    rw [hx3, Q.sub_self] at hx
    have hnum : ((x - C.e3) * (x - C.e3) - (C.e3 - C.e1) * (C.e3 - C.e2)) *
        ((x - C.e3) * (x - C.e3) - (C.e3 - C.e1) * (C.e3 - C.e2)) = 0 := by
      have hmul := congrArg (fun z => z * (4 * (y * y))) hx.symm
      dsimp at hmul
      rw [Q.div_mul_cancel h4y2, Q.zero_mul] at hmul
      exact hmul
    exact Q.sub_eq_zero.mp (eq_zero_of_mul_self_eq_zero hnum)
  · intro hsq
    have hx3 : (C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x = C.e3 := by
      have hsub : (x - C.e3) * (x - C.e3) - (C.e3 - C.e1) * (C.e3 - C.e2) = 0 :=
        Q.sub_eq_zero.mpr hsq
      rw [hsub, Q.zero_mul, Q.zero_div] at hx
      exact Q.sub_eq_zero.mp hx
    have hy3 : (C.deriv x / (2 * y)) *
        (x - ((C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x)) - y = 0 := by
      have hon3 := double_on_curve h_on hy
      dsimp at hon3
      have h0 : C.rhs ((C.deriv x / (2 * y)) * (C.deriv x / (2 * y)) + C.rootSum - 2 * x) = 0 := by
        rw [hx3, C.rhs_e3]
      rw [h0] at hon3
      exact eq_zero_of_mul_self_eq_zero hon3
    exact affine_inj hx3 hy3

end Point
end SplitCurve

end Billiards.PonceletArithmetic
