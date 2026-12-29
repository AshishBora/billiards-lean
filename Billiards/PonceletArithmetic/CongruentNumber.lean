/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.PonceletArithmetic.PeriodParametrizations

/-!
# Theorem 4 & Corollary 4.2: Congruent Numbers ↔ `j = 1728` Confocal Billiards & `E_{√2}` Uniqueness

Formalizes:
1. Exact rational right triangles `RightTriangle` and `IsCongruentNumber`;
2. `billiard_to_right_triangle`: every elliptic midpoint confocal billiard `(a², 2 - a²)`
   (`1 < a² < 2`) yields the explicit rational right triangle
   `(X, Y, Z) = (a²(2 - a²), 2(a² - 1), a⁴ - 2a² + 2)` of area `n = a²(2 - a²)(a² - 1)`;
3. `right_triangle_to_billiard`: every rational right triangle `(X, Y, Z)` is automatically
   non-isosceles (by `Q.sq_ne_two`) and yields `a² = ((X + Y)/Z)² ∈ (1, 2)`,
   `λ = ((X - Y)/Z)² = 2 - a² ∈ (0, 1)` with `n` in the exact same square class as `area`;
4. `elliptic_billiard_iso_congruent_curve`: explicit `Q`-isomorphism from
   `twistedCurve (ellipticMidpointParams a2)` to the congruent number curve
   `E_n : V² = U³ - n² U` mapping `P̃₀ ↦ (d, d²)`, plus the `Φ`-dual hyperbolic midpoint
   caustic `(a², (a² + 1)/2)`;
5. `midpoint_billiard_aperiodic`: universal aperiodicity of every `j = 1728` midpoint billiard,
   conditional on the explicit classical hypothesis `CongruentCurveTorsionBound`;
6. **Corollary 4.2 (`unique_periodic_on_sqrt2`)**: on `E_{√2}` (`a² = 2`), among all periods
   `N ∈ {3, 4, 6, 8}`, `λ = 2/3` (`N = 4` elliptic) is the **unique** rational periodic caustic,
   proved via `Q.sq_ne_two`, `Q.sq_ne_three`, and exact Rational Root Theorem checks on
   `17 λ⁴ - 24 λ³ + 88 λ² - 96 λ + 16 = 0` and `λ⁴ - 72 λ³ + 88 λ² - 32 λ + 16 = 0`;
7. Concrete kernel-checked `example` witnesses for `D = 5, 6, 7, 30`.
-/

namespace Billiards.PonceletArithmetic

open Billiards.NoSlip
open ConfocalParams

-- ============================================================================
-- Rational Right Triangles & Congruent Numbers
-- ============================================================================

/-- A rational right triangle with positive legs `X, Y` and hypotenuse `Z`. -/
structure RightTriangle where
  X : Q
  Y : Q
  Z : Q
  hX : (0 : Q) < X
  hY : (0 : Q) < Y
  hZ : (0 : Q) < Z
  hpyth : X * X + Y * Y = Z * Z

namespace RightTriangle

/-- Area `X * Y / 2` of a rational right triangle. -/
def area (T : RightTriangle) : Q := (T.X * T.Y) / 2

theorem area_pos (T : RightTriangle) : (0 : Q) < T.area :=
  Q.div_pos_of_pos (Q.mul_pos T.hX T.hY) (by decide)

/-- Every rational right triangle is non-isosceles (by irrationality of `√2`). -/
theorem X_ne_Y (T : RightTriangle) : T.X ≠ T.Y := by
  intro hxy
  have hpyth := T.hpyth
  rw [hxy] at hpyth
  have hY_ne : T.Y ≠ 0 := Q.ne_of_gt T.hY
  have hsq : (T.Z / T.Y) * (T.Z / T.Y) = 2 := by grind
  exact Q.sq_ne_two (T.Z / T.Y) hsq

end RightTriangle

/-- `D : Q` is a congruent number if it is the area of some rational right triangle. -/
def IsCongruentNumber (D : Q) : Prop :=
  ∃ T : RightTriangle, T.area = D

/-- Two rationals lie in the same multiplicative square class `a = b · c²` (`c ≠ 0`). -/
def SameSquareClass (a b : Q) : Prop :=
  ∃ c : Q, c ≠ 0 ∧ a = b * (c * c)

-- ============================================================================
-- Midpoint Confocal Billiards (`j = 1728`) & Congruent Number Curve `E_n`
-- ============================================================================

/-- Elliptic midpoint confocal billiard `(a², 2 - a²)` for `1 < a² < 2`. -/
def ellipticMidpointParams (a2 : Q) (h1 : (1 : Q) < a2) (h2 : a2 < 2) : ConfocalParams where
  a2 := a2
  lam := 2 - a2
  ha2 := h1
  hlam_pos := Q.sub_pos.mpr h2
  hlam_lt := by
    rw [← Q.sub_pos]
    have : a2 - (2 - a2) = 2 * (a2 - 1) := by grind
    rw [this]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr h1)
  hlam_ne_one := by
    intro h
    have : a2 = 1 := by grind
    exact Q.ne_of_gt h1 this

/-- Hyperbolic midpoint confocal billiard `(a², (a² + 1) / 2)` for `a² > 1`. -/
def hyperbolicMidpointParams (a2 : Q) (h1 : (1 : Q) < a2) : ConfocalParams where
  a2 := a2
  lam := (a2 + 1) / 2
  ha2 := h1
  hlam_pos := Q.div_pos_of_pos (Q.add_pos (Q.lt_trans (by decide) h1) (by decide)) (by decide)
  hlam_lt := by
    rw [← Q.sub_pos]
    have : a2 - (a2 + 1) / 2 = (a2 - 1) / 2 := by grind
    rw [this]; exact Q.div_pos_of_pos (Q.sub_pos.mpr h1) (by decide)
  hlam_ne_one := by
    intro h
    have : a2 = 1 := by grind
    exact Q.ne_of_gt h1 this

/-- The `Φ`-dual of the hyperbolic midpoint caustic `(a², (a² + 1)/2)` is the elliptic midpoint
caustic `(2 a² / (a² + 1), 2 / (a² + 1))`. -/
theorem confocalDual_hyperbolicMidpoint (a2 : Q) (h1 : (1 : Q) < a2) :
    let p := confocalDual (hyperbolicMidpointParams a2 h1)
    p.a2 = (2 * a2) / (a2 + 1) ∧ p.lam = 2 - p.a2 ∧ (1 : Q) < p.a2 ∧ p.a2 < 2 := by
  intro p
  have ha_pos : (0 : Q) < a2 := Q.lt_trans (by decide) h1
  have hden_pos : (0 : Q) < a2 + 1 := Q.add_pos ha_pos (by decide)
  have hden_ne : a2 + 1 ≠ 0 := Q.ne_of_gt hden_pos
  have ha2_eq : p.a2 = (2 * a2) / (a2 + 1) := by
    simp only [p, confocalDual, hyperbolicMidpointParams]; grind
  have hlam_eq : p.lam = 2 - p.a2 := by
    simp only [p, confocalDual, hyperbolicMidpointParams]; grind
  have hlt2 : p.a2 < 2 := by
    rw [ha2_eq, ← Q.sub_pos]
    have : 2 - (2 * a2) / (a2 + 1) = 2 / (a2 + 1) := by grind
    rw [this]; exact Q.div_pos_of_pos (by decide) hden_pos
  exact ⟨ha2_eq, hlam_eq, p.ha2, hlt2⟩

/-- Congruent number elliptic curve `E_n : V² = (U + n) U (U - n) = U³ - n² U` for `n > 0`. -/
def congruentCurve (n : Q) (hn : (0 : Q) < n) : SplitCurve where
  e1 := -n
  e2 := 0
  e3 := n
  h12 := by
    intro h
    have : n = 0 := by grind
    exact Q.ne_of_gt hn this
  h13 := by
    intro h
    have : 2 * n = 0 := by grind
    rcases Q.mul_eq_zero.mp this with h2 | hn0
    · exact absurd h2 (by decide)
    · exact Q.ne_of_gt hn hn0
  h23 := Q.ne_of_lt hn

-- ============================================================================
-- Theorem 4: Exact Bijection & `Q`-Isomorphism with `E_n`
-- ============================================================================

/-- **Theorem 4 (Forward):** Every rational `j = 1728` elliptic midpoint billiard `(a², 2 - a²)`
produces the explicit rational right triangle `(a²(2 - a²), 2(a² - 1), a⁴ - 2a² + 2)` of area
`n = a²(2 - a²)(a² - 1)`. -/
def billiard_to_right_triangle (a2 : Q) (h1 : (1 : Q) < a2) (h2 : a2 < 2) : RightTriangle where
  X := a2 * (2 - a2)
  Y := 2 * (a2 - 1)
  Z := a2 * a2 - 2 * a2 + 2
  hX := Q.mul_pos (Q.lt_trans (by decide) h1) (Q.sub_pos.mpr h2)
  hY := Q.mul_pos (by decide) (Q.sub_pos.mpr h1)
  hZ := by
    have : a2 * a2 - 2 * a2 + 2 = (a2 - 1) * (a2 - 1) + 1 := by grind
    rw [this]
    exact Q.add_pos (Q.sq_pos_of_ne_zero (Q.ne_of_gt (Q.sub_pos.mpr h1))) (by decide)
  hpyth := by grind

theorem billiard_to_right_triangle_area (a2 : Q) (h1 : (1 : Q) < a2) (h2 : a2 < 2) :
    (billiard_to_right_triangle a2 h1 h2).area = a2 * (2 - a2) * (a2 - 1) := by
  simp only [RightTriangle.area, billiard_to_right_triangle]; grind

/-- **Theorem 4 (Converse):** Every rational right triangle `(X, Y, Z)` produces a rational
`j = 1728` elliptic midpoint billiard `a² = ((X + Y)/Z)² ∈ (1, 2)`, `λ = ((X - Y)/Z)² = 2 - a²`
whose congruent parameter `n = a²(2 - a²)(a² - 1)` lies in the same square class as `T.area`. -/
theorem right_triangle_to_billiard (T : RightTriangle) :
    let a2 := ((T.X + T.Y) / T.Z) * ((T.X + T.Y) / T.Z)
    let lam := ((T.X - T.Y) / T.Z) * ((T.X - T.Y) / T.Z)
    (1 : Q) < a2 ∧ a2 < 2 ∧ lam = 2 - a2 ∧
    SameSquareClass (a2 * (2 - a2) * (a2 - 1)) T.area := by
  intro a2 lam
  have hZ_ne : T.Z ≠ 0 := Q.ne_of_gt T.hZ
  have hpyth := T.hpyth
  have hsum : a2 + lam = 2 := by
    simp only [a2, lam]; grind
  have hlam_eq : lam = 2 - a2 := by grind
  have hlam_pos : (0 : Q) < lam := by
    simp only [lam]
    have hne : (T.X - T.Y) / T.Z ≠ 0 := by
      intro h0
      have hsub : T.X - T.Y = 0 := by grind
      exact T.X_ne_Y (Q.sub_eq_zero.mp hsub)
    exact Q.sq_pos_of_ne_zero hne
  have ha2_lt2 : a2 < 2 := by
    rw [← Q.sub_pos, ← hlam_eq]; exact hlam_pos
  have ha2_gt1 : (1 : Q) < a2 := by
    rw [← Q.sub_pos]
    have hdiff : a2 - 1 = (2 * T.X * T.Y) / (T.Z * T.Z) := by
      simp only [a2]; grind
    rw [hdiff]
    exact Q.div_pos_of_pos (Q.mul_pos (Q.mul_pos (by decide) T.hX) T.hY)
      (Q.mul_pos T.hZ T.hZ)
  refine ⟨ha2_gt1, ha2_lt2, hlam_eq, ?_⟩
  refine ⟨2 * (T.X + T.Y) * (T.X - T.Y) / (T.Z * T.Z * T.Z), ?_, ?_⟩
  · intro hc0
    have hprod : 2 * (T.X + T.Y) * (T.X - T.Y) = 0 := by grind
    rcases Q.mul_eq_zero.mp hprod with h1 | h2
    · rcases Q.mul_eq_zero.mp h1 with h2' | hsum0
      · exact absurd h2' (by decide)
      · exact Q.ne_of_gt (Q.add_pos T.hX T.hY) hsum0
    · exact T.X_ne_Y (Q.sub_eq_zero.mp h2)
  · simp only [RightTriangle.area, a2]; grind

/-- **Theorem 4 (`Q`-Isomorphism with `E_n`):** For every `1 < a² < 2`, the translation
`(U, V) ↦ (U + d, V)` with `d = a²(2 - a²)` is a `Q`-isomorphism from
`twistedCurve (ellipticMidpointParams a2 h1 h2)` to `congruentCurve n` (`n = d(a² - 1)`),
mapping `P̃₀ ↦ (d, d²)` and preserving `double`. -/
def midpointToCongruent (a2 : Q) (h1 : (1 : Q) < a2) (h2 : a2 < 2) :
    let p := ellipticMidpointParams a2 h1 h2
    let n := a2 * (2 - a2) * (a2 - 1)
    let hn : (0 : Q) < n :=
      Q.mul_pos (Q.mul_pos (Q.lt_trans (by decide) h1) (Q.sub_pos.mpr h2)) (Q.sub_pos.mpr h1)
    SplitCurve.Point (twistedCurve p) → SplitCurve.Point (congruentCurve n hn)
  | .O => .O
  | .affine U V h_on =>
    .affine (U + a2 * (2 - a2)) V (by
      simp only [twistedCurve, ellipticMidpointParams, congruentCurve, SplitCurve.rhs, D] at h_on ⊢
      grind)

theorem elliptic_billiard_iso_congruent_curve (a2 : Q) (h1 : (1 : Q) < a2) (h2 : a2 < 2) :
    let p := ellipticMidpointParams a2 h1 h2
    let d := a2 * (2 - a2)
    let n := d * (a2 - 1)
    let hn : (0 : Q) < n :=
      Q.mul_pos (Q.mul_pos (Q.lt_trans (by decide) h1) (Q.sub_pos.mpr h2)) (Q.sub_pos.mpr h1)
    ∃ h_on : (d * d) * (d * d) = (congruentCurve n hn).rhs d,
      midpointToCongruent a2 h1 h2 (P0_tilde p) = .affine d (d * d) h_on ∧
      SplitCurve.Point.double (midpointToCongruent a2 h1 h2 (P0_tilde p)) ≠ .O := by
  intro p d n hn
  have h_on : (d * d) * (d * d) = (congruentCurve n hn).rhs d := by
    simp only [congruentCurve, SplitCurve.rhs, n, d]; grind
  refine ⟨h_on, ?_, ?_⟩
  · simp only [midpointToCongruent, P0_tilde, D, p, ellipticMidpointParams]
    exact SplitCurve.Point.affine_inj (by dsimp only [d]; grind) (by dsimp only [d]; grind)
  · have hd_pos : (0 : Q) < d := Q.mul_pos (Q.lt_trans (by decide) h1) (Q.sub_pos.mpr h2)
    have hd2_ne : d * d ≠ 0 := Q.ne_of_gt (Q.mul_pos hd_pos hd_pos)
    have heq : midpointToCongruent a2 h1 h2 (P0_tilde p) = .affine d (d * d) h_on := by
      simp only [midpointToCongruent, P0_tilde, D, p, ellipticMidpointParams]
      exact SplitCurve.Point.affine_inj (by dsimp only [d]; grind) (by dsimp only [d]; grind)
    rw [heq]
    simp only [SplitCurve.Point.double, hd2_ne, ↓reduceDIte]
    intro h; cases h

/-- Explicit classical hypothesis (Fermat–Mordell): every rational torsion point on the congruent
number curve `E_n : V² = U³ - n² U` is 2-torsion (`E_n(Q)_tors ≅ Z/2 × Z/2`). -/
def CongruentCurveTorsionBound (n : Q) (hn : (0 : Q) < n) : Prop :=
  ∀ (P : SplitCurve.Point (congruentCurve n hn)),
    (∃ k : Nat, 0 < k ∧ SplitCurve.Point.smul k P = .O) →
    SplitCurve.Point.double P = .O

/-- **Theorem 4 (Universal Aperiodicity):** Conditional on `CongruentCurveTorsionBound`, the image
of `P̃₀` on `E_n` has infinite order for every rational elliptic midpoint billiard `(a², 2 - a²)`. -/
theorem midpoint_billiard_aperiodic (a2 : Q) (h1 : (1 : Q) < a2) (h2 : a2 < 2)
    (hTors : CongruentCurveTorsionBound (a2 * (2 - a2) * (a2 - 1))
      (Q.mul_pos (Q.mul_pos (Q.lt_trans (by decide) h1) (Q.sub_pos.mpr h2)) (Q.sub_pos.mpr h1))) :
    ¬ ∃ k : Nat, 0 < k ∧
      SplitCurve.Point.smul k
        (midpointToCongruent a2 h1 h2 (P0_tilde (ellipticMidpointParams a2 h1 h2))) = .O := by
  intro hfin
  have h2_eq := hTors _ hfin
  obtain ⟨_, _, hne⟩ := elliptic_billiard_iso_congruent_curve a2 h1 h2
  exact hne h2_eq

-- ============================================================================
-- Corollary 4.2: Complete Classification of Rational Caustics on E_{√2} (a² = 2)
-- ============================================================================

/-- Necessary polynomial condition for `3 P̃₀ = T_λ` at `a² = 2`: `λ² + 12 λ - 12 = 0`. -/
private theorem smul3_P0_eq_T_lam_at_2 (p : ConfocalParams) (ha2 : p.a2 = 2)
    (h3 : SplitCurve.Point.smul 3 (P0_tilde p) = T_lam p) :
    p.lam * p.lam + 12 * p.lam - 12 = 0 := by
  rw [SplitCurve.Point.smul_three] at h3
  obtain ⟨h_on2, hd⟩ := double_P0_eq p
  rw [hd] at h3
  simp only [P0_tilde, T_lam, SplitCurve.Point.T3, twistedCurve, SplitCurve.Point.add] at h3
  by_cases hu : U2_P0 p = 0
  · simp only [hu, ↓reduceDIte] at h3
    have hv : V2_P0 p = -(p.D * p.D) := by simp only [V2_P0, hu]; grind
    have hne : V2_P0 p ≠ p.D * p.D := by
      rw [hv]; intro h
      have h2 : (2 : Q) * (p.D * p.D) = 0 := by grind
      rcases Q.mul_eq_zero.mp h2 with h0 | h0
      · exact absurd h0 (by decide)
      · exact p.P0_tilde_y_ne_zero h0
    simp [hne] at h3
  · simp only [hu, ↓reduceDIte] at h3
    injection h3 with hx3 hy3
    let m := (p.D * p.D - V2_P0 p) / (0 - U2_P0 p)
    have hneg : (0 : Q) - U2_P0 p ≠ 0 := by intro h; apply hu; grind
    have hm_def : m * (0 - U2_P0 p) = p.D * p.D - V2_P0 p := Q.div_mul_cancel hneg
    have hx3' : m * m + (p.D * p.a2 + p.D + p.D * p.lam) - U2_P0 p - 0 = p.D * p.lam := hx3
    have hy3' : m * (U2_P0 p - p.D * p.lam) - V2_P0 p = 0 := by
      have : m * (U2_P0 p - (m * m + (p.D * p.a2 + p.D + p.D * p.lam) - U2_P0 p - 0)) - V2_P0 p = 0 := hy3
      rw [hx3'] at this; exact this
    have hm_val : m = p.a2 := by
      have hD : p.D ≠ 0 := p.D_ne_zero
      have hl : p.lam ≠ 0 := p.lam_ne_zero
      have hDl : p.D * p.lam ≠ 0 := by
        intro h; rcases Q.mul_eq_zero.mp h with h1 | h2
        · exact hD h1
        · exact hl h2
      have h1 : m * (p.D * p.lam) = p.a2 * (p.D * p.lam) := by
        have hstep : m * (p.D * p.lam) = -(p.D * p.D) := by
          clear h_on2 hd hx3 hy3 hx3' hD hl hDl
          grind
        rw [hstep]
        clear hstep h_on2 hd hx3 hy3 hx3' hy3' hm_def hneg hu hD hl hDl
        simp only [D]; grind
      exact Q.mul_right_cancel hDl h1
    rw [hm_val] at hx3'
    clear h_on2 hd hx3 hy3 hy3' hm_def hneg hu hm_val m
    simp only [U2_P0, m0_P0, D, ha2] at hx3'
    grind

/-- Necessary polynomial condition for `3 P̃₀ = T₁` at `a² = 2`: `7 λ² - 4 λ - 4 = 0`. -/
private theorem smul3_P0_eq_T_1_at_2 (p : ConfocalParams) (ha2 : p.a2 = 2)
    (h3 : SplitCurve.Point.smul 3 (P0_tilde p) = T_1 p) :
    7 * p.lam * p.lam - 4 * p.lam - 4 = 0 := by
  rw [SplitCurve.Point.smul_three] at h3
  obtain ⟨h_on2, hd⟩ := double_P0_eq p
  rw [hd] at h3
  simp only [P0_tilde, T_1, SplitCurve.Point.T2, twistedCurve, SplitCurve.Point.add] at h3
  by_cases hu : U2_P0 p = 0
  · simp only [hu, ↓reduceDIte] at h3
    have hv : V2_P0 p = -(p.D * p.D) := by simp only [V2_P0, hu]; grind
    have hne : V2_P0 p ≠ p.D * p.D := by
      rw [hv]; intro h
      have h2 : (2 : Q) * (p.D * p.D) = 0 := by grind
      rcases Q.mul_eq_zero.mp h2 with h0 | h0
      · exact absurd h0 (by decide)
      · exact p.P0_tilde_y_ne_zero h0
    simp [hne] at h3
  · simp only [hu, ↓reduceDIte] at h3
    injection h3 with hx3 hy3
    let m := (p.D * p.D - V2_P0 p) / (0 - U2_P0 p)
    have hneg : (0 : Q) - U2_P0 p ≠ 0 := by intro h; apply hu; grind
    have hm_def : m * (0 - U2_P0 p) = p.D * p.D - V2_P0 p := Q.div_mul_cancel hneg
    have hx3' : m * m + (p.D * p.a2 + p.D + p.D * p.lam) - U2_P0 p - 0 = p.D := hx3
    have hy3' : m * (U2_P0 p - p.D) - V2_P0 p = 0 := by
      have : m * (U2_P0 p - (m * m + (p.D * p.a2 + p.D + p.D * p.lam) - U2_P0 p - 0)) - V2_P0 p = 0 := hy3
      rw [hx3'] at this; exact this
    have hm_val : m = -p.D := by
      have hD : p.D ≠ 0 := p.D_ne_zero
      have h1 : m * p.D = (-p.D) * p.D := by
        clear h_on2 hd hx3 hy3 hx3' hD
        grind
      exact Q.mul_right_cancel hD h1
    rw [hm_val] at hx3'
    clear h_on2 hd hx3 hy3 hy3' hm_def hneg hu hm_val m
    simp only [U2_P0, m0_P0, D, ha2] at hx3'
    grind

/-- Elementary coprime divisibility helper: if `gcd a b = 1` and `a ∣ b * c`, then `a ∣ c`. -/
private theorem nat_dvd_of_gcd_one_mul {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hcop, Nat.one_mul]
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd

private theorem nat_dvd_of_gcd_one_pow4 {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (hdvd : a ∣ b * b * b * b * c) : a ∣ c := by
  have h1 : a ∣ b * (b * b * b * c) := by
    have : b * b * b * b * c = b * (b * b * b * c) := by grind
    rwa [← this]
  have h2 := nat_dvd_of_gcd_one_mul hcop h1
  have h3 : a ∣ b * (b * b * c) := by
    have : b * b * b * c = b * (b * b * c) := by grind
    rwa [← this]
  have h4 := nat_dvd_of_gcd_one_mul hcop h3
  have h5 : a ∣ b * (b * c) := by
    have : b * b * c = b * (b * c) := by grind
    rwa [← this]
  have h6 := nat_dvd_of_gcd_one_mul hcop h5
  exact nat_dvd_of_gcd_one_mul hcop h6

private theorem ofInt_pow (z : Int) : ∀ n : Nat, Q.ofInt (z ^ n) = (Q.ofInt z) ^ n
  | 0 => rfl
  | n + 1 => by
    rw [Int.pow_succ, Q.ofInt_mul, ofInt_pow z n, Q.pow_succ]

private theorem dvd_16_cases {m : Nat} (h : m ∣ 16) :
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 := by
  have hle : m ≤ 16 := Nat.le_of_dvd (by decide) h
  match m with
  | 0 => rcases h with ⟨k, hk⟩; simp at hk
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (Or.inl rfl)
  | 4 => exact Or.inr (Or.inr (Or.inl rfl))
  | 8 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 16 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    exfalso; exact absurd h (by decide)
  | _ + 17 => omega

private theorem dvd_17_cases {m : Nat} (h : m ∣ 17) : m = 1 ∨ m = 17 := by
  have hle : m ≤ 17 := Nat.le_of_dvd (by decide) h
  match m with
  | 0 => rcases h with ⟨k, hk⟩; simp at hk
  | 1 => exact Or.inl rfl
  | 17 => exact Or.inr rfl
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    exfalso; exact absurd h (by decide)
  | _ + 18 => omega

/-- Rational Root Theorem check: `17 λ⁴ - 24 λ³ + 88 λ² - 96 λ + 16 = 0` has NO rational roots. -/
theorem quartic_N8_ell_sqrt2_no_rat_root (lam : Q) :
    17 * lam ^ 4 - 24 * lam ^ 3 + 88 * lam ^ 2 - 96 * lam + 16 ≠ 0 := by
  intro h
  -- Convert `lam = p / q` to integer equation `17 p^4 - 24 p^3 q + 88 p^2 q^2 - 96 p q^3 + 16 q^4 = 0`
  let p : Int := lam.num
  let q : Nat := lam.den
  have hlam_eq : lam * (q : Q) = (p : Q) := by
    rw [Q.mul_eq_iff]
    change lam.num * (q : Int) * 1 = p * ((lam.den * 1 : Nat) : Int)
    simp [p, q]
  have hint_Q : (17 * p ^ 4 - 24 * p ^ 3 * (q : Int) + 88 * p ^ 2 * (q : Int) ^ 2 -
      96 * p * (q : Int) ^ 3 + 16 * (q : Int) ^ 4 : Int) = 0 := by
    rw [← Q.ofInt_inj]
    have hcast : Q.ofInt (17 * p ^ 4 - 24 * p ^ 3 * (q : Int) + 88 * p ^ 2 * (q : Int) ^ 2 -
        96 * p * (q : Int) ^ 3 + 16 * (q : Int) ^ 4) =
        (17 * lam ^ 4 - 24 * lam ^ 3 + 88 * lam ^ 2 - 96 * lam + 16) * (q : Q) ^ 4 := by
      simp only [Q.ofInt_add, Q.ofInt_sub, Q.ofInt_mul, ofInt_pow]
      change 17 * (p : Q) ^ 4 - 24 * (p : Q) ^ 3 * (q : Q) +
          88 * (p : Q) ^ 2 * (q : Q) ^ 2 - 96 * (p : Q) * (q : Q) ^ 3 +
          16 * (q : Q) ^ 4 = _
      grind
    rw [hcast, h, Q.zero_mul]; rfl
  -- From `hint_Q`: `p.natAbs ∣ 16` and `q ∣ 17`
  have hp_dvd : p.natAbs ∣ 16 := by
    have hd_int : p ∣ 16 * (q : Int) ^ 4 := by
      refine ⟨-(17 * p ^ 3 - 24 * p ^ 2 * (q : Int) + 88 * p * (q : Int) ^ 2 -
        96 * (q : Int) ^ 3), ?_⟩
      grind
    have hd_nat : p.natAbs ∣ q * q * q * q * 16 := by
      obtain ⟨k, hk⟩ := hd_int
      refine ⟨k.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hk
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : (16 : Int).natAbs = 16 := rfl
      rw [this] at h1
      grind
    exact nat_dvd_of_gcd_one_pow4 lam.reduced hd_nat
  have hq_dvd : q ∣ 17 := by
    have hd_int : (q : Int) ∣ 17 * p ^ 4 := by
      refine ⟨24 * p ^ 3 - 88 * p ^ 2 * (q : Int) + 96 * p * (q : Int) ^ 2 -
        16 * (q : Int) ^ 3, ?_⟩
      grind
    have hd_nat : q ∣ p.natAbs * p.natAbs * p.natAbs * p.natAbs * 17 := by
      obtain ⟨k, hk⟩ := hd_int
      refine ⟨k.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hk
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : (17 : Int).natAbs = 17 := rfl
      rw [this] at h1
      grind
    have hcop : Nat.gcd q p.natAbs = 1 := by rw [Nat.gcd_comm]; exact lam.reduced
    exact nat_dvd_of_gcd_one_pow4 hcop hd_nat
  have hp_cases := dvd_16_cases hp_dvd
  have hq_cases := dvd_17_cases hq_dvd
  have hsign : p = (p.natAbs : Int) ∨ p = -(p.natAbs : Int) := by omega
  rcases hq_cases with hq | hq <;>
    rcases hp_cases with hp | hp | hp | hp | hp <;>
    rcases hsign with hs | hs
  all_goals
    rw [hs, hp, hq] at hint_Q
    exact absurd hint_Q (by decide)

/-- Rational Root Theorem check: `λ⁴ - 72 λ³ + 88 λ² - 32 λ + 16 = 0` has NO rational roots. -/
theorem quartic_N8_hyp_sqrt2_no_rat_root (lam : Q) :
    lam ^ 4 - 72 * lam ^ 3 + 88 * lam ^ 2 - 32 * lam + 16 ≠ 0 := by
  intro h
  let p : Int := lam.num
  let q : Nat := lam.den
  have hq_pos : 0 < q := lam.den_pos
  have hlam_eq : lam * (q : Q) = (p : Q) := by
    rw [Q.mul_eq_iff]
    change lam.num * (q : Int) * 1 = p * ((lam.den * 1 : Nat) : Int)
    simp [p, q]
  have hint_Q : (p ^ 4 - 72 * p ^ 3 * (q : Int) + 88 * p ^ 2 * (q : Int) ^ 2 -
      32 * p * (q : Int) ^ 3 + 16 * (q : Int) ^ 4 : Int) = 0 := by
    rw [← Q.ofInt_inj]
    have hcast : Q.ofInt (p ^ 4 - 72 * p ^ 3 * (q : Int) + 88 * p ^ 2 * (q : Int) ^ 2 -
        32 * p * (q : Int) ^ 3 + 16 * (q : Int) ^ 4) =
        (lam ^ 4 - 72 * lam ^ 3 + 88 * lam ^ 2 - 32 * lam + 16) * (q : Q) ^ 4 := by
      simp only [Q.ofInt_add, Q.ofInt_sub, Q.ofInt_mul, ofInt_pow]
      change (p : Q) ^ 4 - 72 * (p : Q) ^ 3 * (q : Q) +
          88 * (p : Q) ^ 2 * (q : Q) ^ 2 - 32 * (p : Q) * (q : Q) ^ 3 +
          16 * (q : Q) ^ 4 = _
      grind
    rw [hcast, h, Q.zero_mul]; rfl
  have hp_dvd : p.natAbs ∣ 16 := by
    have hd_int : p ∣ 16 * (q : Int) ^ 4 := by
      refine ⟨-(p ^ 3 - 72 * p ^ 2 * (q : Int) + 88 * p * (q : Int) ^ 2 -
        32 * (q : Int) ^ 3), ?_⟩
      grind
    have hd_nat : p.natAbs ∣ q * q * q * q * 16 := by
      obtain ⟨k, hk⟩ := hd_int
      refine ⟨k.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hk
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      have : (16 : Int).natAbs = 16 := rfl
      rw [this] at h1
      grind
    exact nat_dvd_of_gcd_one_pow4 lam.reduced hd_nat
  have hq_dvd : q ∣ 1 := by
    have hd_int : (q : Int) ∣ p ^ 4 := by
      refine ⟨72 * p ^ 3 - 88 * p ^ 2 * (q : Int) + 32 * p * (q : Int) ^ 2 -
        16 * (q : Int) ^ 3, ?_⟩
      grind
    have hd_nat : q ∣ p.natAbs * p.natAbs * p.natAbs * p.natAbs * 1 := by
      obtain ⟨k, hk⟩ := hd_int
      refine ⟨k.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hk
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      grind
    have hcop : Nat.gcd q p.natAbs = 1 := by rw [Nat.gcd_comm]; exact lam.reduced
    exact nat_dvd_of_gcd_one_pow4 hcop hd_nat
  have hq1 : q = 1 := Nat.le_antisymm (Nat.le_of_dvd (by decide) hq_dvd) hq_pos
  have hp_cases := dvd_16_cases hp_dvd
  have hsign : p = (p.natAbs : Int) ∨ p = -(p.natAbs : Int) := by omega
  rcases hp_cases with hp | hp | hp | hp | hp <;>
    rcases hsign with hs | hs
  all_goals
    rw [hs, hp, hq1] at hint_Q
    exact absurd hint_Q (by decide)

/-- **Corollary 4.2 (`unique_periodic_on_sqrt2`):** On `E_{√2} : x²/2 + y² = 1` (`a² = 2`),
if a rational confocal caustic `λ ∈ Q ∩ (0, 2) \ {1}` satisfies ANY of the closure conditions
for `N ∈ {3, 4, 6, 8}`, then `λ = 2/3` (`N = 4` elliptic). -/
theorem unique_periodic_on_sqrt2 (p : ConfocalParams) (ha2 : p.a2 = 2)
    (hclosure :
      SplitCurve.Point.smul 2 (P0_tilde p) = T_lam p ∨
      SplitCurve.Point.smul 2 (P0_tilde p) = T_1 p ∨
      SplitCurve.Point.smul 2 (P0_tilde p) = T_a2 p ∨
      SplitCurve.Point.smul 3 (P0_tilde p) = .O ∨
      SplitCurve.Point.smul 3 (P0_tilde p) = T_lam p ∨
      SplitCurve.Point.smul 3 (P0_tilde p) = T_1 p ∨
      SplitCurve.Point.smul 3 (P0_tilde p) = T_a2 p ∨
      SplitCurve.Point.smul 4 (P0_tilde p) = T_lam p ∨
      SplitCurve.Point.smul 4 (P0_tilde p) = T_1 p ∨
      SplitCurve.Point.smul 4 (P0_tilde p) = T_a2 p) :
    p.lam = (2 : Q) / 3 := by
  rcases hclosure with h2l | h21 | h2a | h3o | h3l | h31 | h3a | h4l | h41 | h4a
  · -- 2 P̃₀ = T_λ ⇒ Q_λ = 2 - 3λ = 0 ⇒ λ = 2/3
    rw [smul2_P0_eq_T_lam_iff] at h2l
    simp only [Q_lam, ha2] at h2l; grind
  · -- 2 P̃₀ = T₁ ⇒ λ = 2, contradicts λ < a² = 2
    rw [smul2_P0_eq_T_1_iff] at h21
    simp only [Q_1, ha2] at h21
    have hlt := p.hlam_lt; rw [ha2] at hlt
    have heq : p.lam = 2 := by grind
    exact absurd heq (Q.ne_of_lt hlt)
  · exact absurd h2a (no_Ta2_branch_2 p)
  · -- 3 P̃₀ = O ⇒ ((2 - 3λ)/(2λ))² = 2, contradicts √2 ∉ Q
    rw [smul3_P0_eq_O_iff] at h3o
    simp only [U2_P0, m0_P0, D, ha2] at h3o
    have hl : p.lam ≠ 0 := p.lam_ne_zero
    have hsq : ((2 - 3 * p.lam) / (2 * p.lam)) * ((2 - 3 * p.lam) / (2 * p.lam)) = 2 := by grind
    exact absurd hsq (Q.sq_ne_two _)
  · -- 3 P̃₀ = T_λ ⇒ ((λ + 6)/4)² = 3, contradicts √3 ∉ Q
    have hpoly := smul3_P0_eq_T_lam_at_2 p ha2 h3l
    have hsq : ((p.lam + 6) / 4) * ((p.lam + 6) / 4) = 3 := by grind
    exact absurd hsq (Q.sq_ne_three _)
  · -- 3 P̃₀ = T₁ ⇒ ((7λ - 2)/4)² = 2, contradicts √2 ∉ Q
    have hpoly := smul3_P0_eq_T_1_at_2 p ha2 h31
    have hsq : ((7 * p.lam - 2) / 4) * ((7 * p.lam - 2) / 4) = 2 := by grind
    exact absurd hsq (Q.sq_ne_two _)
  · exact absurd h3a (no_Ta2_branch_3 p)
  · -- 4 P̃₀ = T_λ ⇒ quartic_N8_ell_sqrt2_no_rat_root
    by_cases hv : V2_P0 p = 0
    · rw [SplitCurve.Point.smul_four] at h4l
      obtain ⟨_, hd⟩ := double_P0_eq p; rw [hd] at h4l
      simp only [SplitCurve.Point.double, hv, ↓reduceDIte] at h4l
      exact absurd h4l.symm (SplitCurve.Point.T3_ne_O _)
    · rw [smul4_P0_eq_T_lam_iff p hv] at h4l
      simp only [Q_lam, ha2] at h4l
      have hq : 17 * p.lam ^ 4 - 24 * p.lam ^ 3 + 88 * p.lam ^ 2 - 96 * p.lam + 16 = 0 := by grind
      exact absurd hq (quartic_N8_ell_sqrt2_no_rat_root p.lam)
  · -- 4 P̃₀ = T₁ ⇒ quartic_N8_hyp_sqrt2_no_rat_root
    by_cases hv : V2_P0 p = 0
    · rw [SplitCurve.Point.smul_four] at h41
      obtain ⟨_, hd⟩ := double_P0_eq p; rw [hd] at h41
      simp only [SplitCurve.Point.double, hv, ↓reduceDIte] at h41
      exact absurd h41.symm (SplitCurve.Point.T2_ne_O _)
    · rw [smul4_P0_eq_T_1_iff p hv] at h41
      simp only [Q_1, ha2] at h41
      have hq : p.lam ^ 4 - 72 * p.lam ^ 3 + 88 * p.lam ^ 2 - 32 * p.lam + 16 = 0 := by grind
      exact absurd hq (quartic_N8_hyp_sqrt2_no_rat_root p.lam)
  · exact absurd h4a (no_Ta2_branch_4 p)

-- ============================================================================
-- Mandatory Concrete Kernel-Checked `example` Witnesses for D = 5, 6, 7, 30
-- ============================================================================

/-- Congruent number `D = 5`: right triangle `(3/2, 20/3, 41/6)` ↔ `(a², λ) = (2401/1681, 961/1681)`. -/
example :
    let T : RightTriangle :=
      ⟨(3 : Q) / 2, (20 : Q) / 3, (41 : Q) / 6, by decide, by decide, by decide, by decide⟩
    T.area = 5 ∧
    ((T.X + T.Y) / T.Z) * ((T.X + T.Y) / T.Z) = (2401 : Q) / 1681 ∧
    ((T.X - T.Y) / T.Z) * ((T.X - T.Y) / T.Z) = (961 : Q) / 1681 := by
  decide

/-- Congruent number `D = 6`: right triangle `(3, 4, 5)` ↔ `(a², λ) = (49/25, 1/25)`. -/
example :
    let T : RightTriangle := ⟨3, 4, 5, by decide, by decide, by decide, by decide⟩
    T.area = 6 ∧
    ((T.X + T.Y) / T.Z) * ((T.X + T.Y) / T.Z) = (49 : Q) / 25 ∧
    ((T.X - T.Y) / T.Z) * ((T.X - T.Y) / T.Z) = (1 : Q) / 25 := by
  decide

/-- Congruent number `D = 7`: right triangle `(35/12, 24/5, 337/60)` ↔ `(214369/113569, 12769/113569)`. -/
example :
    let T : RightTriangle :=
      ⟨(35 : Q) / 12, (24 : Q) / 5, (337 : Q) / 60, by decide, by decide, by decide, by decide⟩
    T.area = 7 ∧
    ((T.X + T.Y) / T.Z) * ((T.X + T.Y) / T.Z) = (214369 : Q) / 113569 ∧
    ((T.X - T.Y) / T.Z) * ((T.X - T.Y) / T.Z) = (12769 : Q) / 113569 := by
  decide

/-- Congruent number `D = 30`: right triangle `(5, 12, 13)` ↔ `(289/169, 49/169)`. -/
example :
    let T : RightTriangle := ⟨5, 12, 13, by decide, by decide, by decide, by decide⟩
    T.area = 30 ∧
    ((T.X + T.Y) / T.Z) * ((T.X + T.Y) / T.Z) = (289 : Q) / 169 ∧
    ((T.X - T.Y) / T.Z) * ((T.X - T.Y) / T.Z) = (49 : Q) / 169 := by
  decide

/-- Non-vacuity witness for Corollary 4.2: `(a², λ) = (2, 2/3)` satisfies the hypotheses and conclusion. -/
example :
    let p := N4_ell_params 2 (by decide)
    p.a2 = 2 ∧ p.lam = (2 : Q) / 3 ∧
    SplitCurve.Point.smul 2 (P0_tilde p) = T_lam p := by
  refine ⟨by decide, by decide, (N4_ell_closure 2 (by decide)).2⟩

end Billiards.PonceletArithmetic
