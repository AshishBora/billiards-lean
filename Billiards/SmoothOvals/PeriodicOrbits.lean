/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Stadia.Monodromy

/-!
# Part V, Module 2: Exact Period-2 & Period-4 Orbit Classification (`Billiards/SmoothOvals/PeriodicOrbits.lean`)

Formalizes **Theorems 2 & 3** for the quartic oval family $Q_{\alpha,\beta,\gamma}(a)$ and
cross-term subfamily $E_\gamma(a) = Q_{1,1,\gamma}(a)$, reusing `Billiards.Stadia.Mat2Q`:
- **Theorem 2 (Period-2 Axis & Diagonal Orbits):**
  - Aspect-invariant product `axis_product_invariant`: $s_V \cdot s_H = \frac{4(\alpha+\gamma)(\beta+\gamma)}{(2-\alpha)(2-\beta)}$.
  - `ellipse_axes_never_both_hyperbolic`: on any ellipse ($\alpha = \beta = 1, \gamma = 0$),
    both axis 2-bounce orbits can never be simultaneously hyperbolic.
  - `cross_quartic_simultaneous_axis_hyperbolic`: on $E_\gamma(a)$ for $\gamma \in (0, 3)$ and
    $1 < (1+\gamma)a^2$, $a^2 < 1+\gamma$, BOTH axis orbits are strictly hyperbolic ($s_V > 2, s_H > 2$).
  - `diagonal_orbit_coexistence`: on $D_4$-symmetric $E_\gamma(1)$ ($2 w_0 + \gamma w_0^2 = 1$),
    the diagonal 2-bounce parameter $s_D = (6 w_0 - 2) / (1 - w_0)$ is strictly elliptic
    ($0 < s_D < 2$) iff $\gamma \in (0, 3)$ ($1/3 < w_0 < 1/2$) and strictly hyperbolic
    ($2 < s_D$) iff $\gamma \in (-1, 0)$ ($1/2 < w_0 < 1$).
- **Theorem 3 (Period-4 Diamond & Square Monodromy):**
  - `diamond_monodromy_factor`: exact rational trace factorization
    `tr(H_diam) + 2 = (cH*L - 2)*(cV*L - 2)` via `Mat2Q.half_period_trace_factor_eq_L`.
  - `diamond_universally_defocusing_E`: on $E_\gamma(a)$ for all $\gamma \in (0, 3)$ and $a > 0$,
    the exact Wojtkowski defocusing ratio is $1/(c_H L) + 1/(c_V L) = 1/(2(1+\gamma)) < 1/2$
    and `2 < tr(H_diam)` (universally strictly hyperbolic!).
  - `square_orbit_quarter_trace`: on $E_\gamma(1)$, `tr(Q_sq) = (14 * w0 - 6) / (1 - w0)`.
-/

namespace Billiards.SmoothOvals

open Billiards.NoSlip
open Billiards.Stadia

/-- Dimensionless stability parameter $s_V = \kappa_V L_V = \frac{2(\alpha+\gamma)}{a^2(2-\beta)}$
for the vertical 2-bounce orbit $(0, -1) \leftrightarrow (0, +1)$ on $Q_{\alpha,\beta,\gamma}(a)$. -/
def sV (a α β γ : Q) : Q := 2 * (α + γ) / (a * a * (2 - β))

/-- Dimensionless stability parameter $s_H = \kappa_H L_H = \frac{2 a^2 (\beta+\gamma)}{2-\alpha}$
for the horizontal 2-bounce orbit $(-a, 0) \leftrightarrow (+a, 0)$ on $Q_{\alpha,\beta,\gamma}(a)$. -/
def sH (a α β γ : Q) : Q := 2 * a * a * (β + γ) / (2 - α)

/-- Dimensionless stability parameter $s_D = \kappa_D L_D = \frac{6 w_0 - 2}{1 - w_0}$
for the diagonal 2-bounce orbit on $D_4$-symmetric $E_\gamma(1)$ ($2 w_0 + \gamma w_0^2 = 1$). -/
def sD (w0 : Q) : Q := (6 * w0 - 2) / (1 - w0)

/-- Dimensionless horizontal reflection strength $c_H L = \frac{2(\beta+\gamma)(a^2+1)}{2-\alpha}$
on the period-4 diamond orbit of $Q_{\alpha,\beta,\gamma}(a)$. -/
def cHL_diam (a α β γ : Q) : Q := 2 * (β + γ) * (a * a + 1) / (2 - α)

/-- Dimensionless vertical reflection strength $c_V L = \frac{2(\alpha+\gamma)(a^2+1)}{a^2(2-\beta)}$
on the period-4 diamond orbit of $Q_{\alpha,\beta,\gamma}(a)$. -/
def cVL_diam (a α β γ : Q) : Q := 2 * (α + γ) * (a * a + 1) / (a * a * (2 - β))

/-- Rescaled half-period monodromy matrix $H_{\text{diam}} = R(c_H L) F(1) R(c_V L) F(1)$
for the period-4 diamond orbit (invariant under $(c, L) \mapsto (c L, 1)$). -/
def H_diam (a α β γ : Q) : Mat2Q :=
  ((Mat2Q.reflMat (cHL_diam a α β γ)).mul (Mat2Q.flightMat 1)).mul
    ((Mat2Q.reflMat (cVL_diam a α β γ)).mul (Mat2Q.flightMat 1))

/-- Dimensionless reflection strength $c_{\text{sq}} L_{\text{sq}} = \frac{4(3 w_0 - 1)}{1 - w_0}$
for the period-4 square orbit on $E_\gamma(1)$. -/
def cL_sq (w0 : Q) : Q := 4 * (3 * w0 - 1) / (1 - w0)

/-- Rescaled quarter-period monodromy matrix $Q_{\text{sq}} = R(c_{\text{sq}} L_{\text{sq}}) F(1)$
for the period-4 square orbit on $E_\gamma(1)$. -/
def Q_sq (w0 : Q) : Mat2Q :=
  (Mat2Q.reflMat (cL_sq w0)).mul (Mat2Q.flightMat 1)

/-- **Theorem 2(a) (Aspect-Invariant Product Identity):**
$s_V \cdot s_H = \frac{4(\alpha+\gamma)(\beta+\gamma)}{(2-\alpha)(2-\beta)}$, independent of $a$. -/
theorem axis_product_invariant (a α β γ : Q) (ha : a ≠ 0) (hα : α ≠ 2) (hβ : β ≠ 2) :
    sV a α β γ * sH a α β γ = 4 * (α + γ) * (β + γ) / ((2 - α) * (2 - β)) := by
  unfold sV sH
  have ha2 : a * a ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero ha)
  have h2α : 2 - α ≠ 0 := by intro h; exact hα (by grind)
  have h2β : 2 - β ≠ 0 := by intro h; exact hβ (by grind)
  grind

/-- **Theorem 2(b) (Ellipse Impossibility):**
On any ellipse ($\alpha = \beta = 1, \gamma = 0$) with $a > 0$, the vertical and horizontal
2-bounce orbits are never simultaneously hyperbolic ($s_V > 2$ and $s_H > 2$). -/
theorem ellipse_axes_never_both_hyperbolic (a : Q) (ha : 0 < a) :
    ¬ (2 < sV a 1 1 0 ∧ 2 < sH a 1 1 0) := by
  rintro ⟨hV, hH⟩
  have hprod : sV a 1 1 0 * sH a 1 1 0 = 4 := by
    rw [axis_product_invariant a 1 1 0 (Q.ne_of_gt ha) (by decide) (by decide)]
    decide
  have hgt4 : (4 : Q) < sV a 1 1 0 * sH a 1 1 0 := by
    have h1 := Q.mul_lt_mul_of_pos_left hH (by decide : (0 : Q) < 2)
    have h2 := Q.mul_lt_mul_of_pos_right hV (Q.lt_trans (by decide : (0 : Q) < 2) hH)
    have h4 : (2 : Q) * 2 = 4 := by decide
    rw [h4] at h1
    exact Q.lt_trans h1 h2
  rw [hprod] at hgt4
  exact Q.ne_of_lt hgt4 rfl

/-- **Theorem 2(c) (Simultaneous Axis Hyperbolicity on $E_\gamma(a)$):**
For every $\gamma \in (0, 3)$ and every $a \ne 0$ with $1 < (1+\gamma) a^2$ and $a^2 < 1+\gamma$,
BOTH axis 2-bounce orbits are strictly hyperbolic: `2 < sV a 1 1 γ ∧ 2 < sH a 1 1 γ`. -/
theorem cross_quartic_simultaneous_axis_hyperbolic (γ a : Q)
    (hγ0 : 0 < γ) (_hγ3 : γ < 3) (ha : a ≠ 0)
    (ha1 : 1 < (1 + γ) * (a * a)) (ha2 : a * a < 1 + γ) :
    2 < sV a 1 1 γ ∧ 2 < sH a 1 1 γ := by
  have ha2_pos : 0 < a * a := Q.sq_pos_of_ne_zero ha
  have _ : 0 < γ := hγ0
  constructor
  · unfold sV
    have h1 : 2 * (a * a) < 2 * (1 + γ) := Q.mul_lt_mul_of_pos_left ha2 (by decide)
    have h2 := Q.div_lt_div_of_pos_right h1 ha2_pos
    have hl : 2 * (a * a) / (a * a) = 2 := by
      have ha2_ne : a * a ≠ 0 := Q.ne_of_gt ha2_pos
      grind
    have hr : 2 * (1 + γ) / (a * a) = 2 * (1 + γ) / (a * a * (2 - 1)) := by grind
    rw [hl, hr] at h2
    exact h2
  · unfold sH
    have h1 := Q.mul_lt_mul_of_pos_left ha1 (by decide : (0 : Q) < 2)
    have hl : (2 : Q) * 1 = 2 := by decide
    have hr : 2 * ((1 + γ) * (a * a)) = 2 * a * a * (1 + γ) / (2 - 1) := by grind
    rw [hl, hr] at h1
    exact h1

/-- **Theorem 2(d) (Diagonal 2-Bounce Orbit Coexistence on $E_\gamma(1)$):**
For any $w_0 \in (0, 1)$ and $\gamma$ satisfying the diagonal boundary equation
$2 w_0 + \gamma w_0^2 = 1$:
1. The diagonal orbit is strictly elliptic (`0 < sD w0 ∧ sD w0 < 2`) iff `1/3 < w0 ∧ w0 < 1/2`
   (equivalently `0 < γ ∧ γ < 3`, coexisting with BOTH hyperbolic axis orbits!).
2. The diagonal orbit is strictly hyperbolic (`2 < sD w0`) iff `1/2 < w0`
   (equivalently `-1 < γ ∧ γ < 0`, coexisting with BOTH elliptic axis orbits!). -/
theorem diagonal_orbit_coexistence (γ w0 : Q)
    (hw0 : 0 < w0) (hw1 : w0 < 1) (hcurve : 2 * w0 + γ * (w0 * w0) = 1) :
    ((0 < sD w0 ∧ sD w0 < 2) ↔ (1 / 3 < w0 ∧ w0 < 1 / 2)) ∧
    ((0 < sD w0 ∧ sD w0 < 2) ↔ (0 < γ ∧ γ < 3)) ∧
    (2 < sD w0 ↔ 1 / 2 < w0) ∧
    (2 < sD w0 ↔ (-1 < γ ∧ γ < 0)) := by
  have h1mw_pos : 0 < 1 - w0 := Q.sub_pos.mpr hw1
  have h1mw_ne : 1 - w0 ≠ 0 := Q.ne_of_gt h1mw_pos
  have hw2_pos : 0 < w0 * w0 := Q.mul_pos hw0 hw0
  have hw2_ne : w0 * w0 ≠ 0 := Q.ne_of_gt hw2_pos
  have hγ_eq : γ = (1 - 2 * w0) / (w0 * w0) := by grind
  have hpos_iff : 0 < sD w0 ↔ 1 / 3 < w0 := by
    unfold sD
    constructor
    · intro h
      have h1 := Q.mul_lt_mul_of_pos_right h h1mw_pos
      have hl : (0 : Q) * (1 - w0) = 0 := by grind
      have hr : (6 * w0 - 2) / (1 - w0) * (1 - w0) = 6 * w0 - 2 := by grind
      rw [hl, hr] at h1
      have h2 := Q.add_lt_add_right h1 2
      have h2l : (0 : Q) + 2 = 2 := by decide
      have h2r : 6 * w0 - 2 + 2 = 6 * w0 := by grind
      rw [h2l, h2r] at h2
      have h3 := Q.div_lt_div_of_pos_right h2 (by decide : (0 : Q) < 6)
      have h3l : (2 : Q) / 6 = 1 / 3 := by decide
      have h3r : 6 * w0 / 6 = w0 := by grind
      rw [h3l, h3r] at h3; exact h3
    · intro h
      have h1 := Q.mul_lt_mul_of_pos_left h (by decide : (0 : Q) < 6)
      have h1l : (6 : Q) * (1 / 3) = 2 := by decide
      rw [h1l] at h1
      exact Q.div_pos_of_pos (Q.sub_pos.mpr h1) h1mw_pos
  have hlt2_iff : sD w0 < 2 ↔ w0 < 1 / 2 := by
    unfold sD
    constructor
    · intro h
      have h1 := Q.mul_lt_mul_of_pos_right h h1mw_pos
      have hl : (6 * w0 - 2) / (1 - w0) * (1 - w0) = 6 * w0 - 2 := by grind
      rw [hl] at h1
      have h2 := Q.sub_pos.mpr h1
      have heq : 2 * (1 - w0) - (6 * w0 - 2) = 8 * (1 / 2 - w0) := by grind
      rw [heq] at h2
      have h3 := Q.div_lt_div_of_pos_right h2 (by decide : (0 : Q) < 8)
      have h3l : (0 : Q) / 8 = 0 := by decide
      have h3r : 8 * (1 / 2 - w0) / 8 = 1 / 2 - w0 := by grind
      rw [h3l, h3r] at h3
      exact Q.sub_pos.mp h3
    · intro h
      have hdiff : 0 < 2 * (1 - w0) - (6 * w0 - 2) := by
        have heq : 2 * (1 - w0) - (6 * w0 - 2) = 8 * (1 / 2 - w0) := by grind
        rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr h)
      have h1 := Q.div_lt_div_of_pos_right (Q.sub_pos.mp hdiff) h1mw_pos
      have hr : 2 * (1 - w0) / (1 - w0) = 2 := by grind
      rw [hr] at h1; exact h1
  have hgt2_iff : 2 < sD w0 ↔ 1 / 2 < w0 := by
    unfold sD
    constructor
    · intro h
      have h1 := Q.mul_lt_mul_of_pos_right h h1mw_pos
      have hr : (6 * w0 - 2) / (1 - w0) * (1 - w0) = 6 * w0 - 2 := by grind
      rw [hr] at h1
      have h2 := Q.sub_pos.mpr h1
      have heq : 6 * w0 - 2 - 2 * (1 - w0) = 8 * (w0 - 1 / 2) := by grind
      rw [heq] at h2
      have h3 := Q.div_lt_div_of_pos_right h2 (by decide : (0 : Q) < 8)
      have h3l : (0 : Q) / 8 = 0 := by decide
      have h3r : 8 * (w0 - 1 / 2) / 8 = w0 - 1 / 2 := by grind
      rw [h3l, h3r] at h3
      exact Q.sub_pos.mp h3
    · intro h
      have hdiff : 0 < (6 * w0 - 2) - 2 * (1 - w0) := by
        have heq : (6 * w0 - 2) - 2 * (1 - w0) = 8 * (w0 - 1 / 2) := by grind
        rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr h)
      have h1 := Q.div_lt_div_of_pos_right (Q.sub_pos.mp hdiff) h1mw_pos
      have hl : 2 * (1 - w0) / (1 - w0) = 2 := by grind
      rw [hl] at h1; exact h1
  have hγ_pos_iff : 0 < γ ↔ w0 < 1 / 2 := by
    rw [hγ_eq]
    constructor
    · intro h
      have h1 := Q.mul_lt_mul_of_pos_right h hw2_pos
      have hl : (0 : Q) * (w0 * w0) = 0 := by grind
      have hr : (1 - 2 * w0) / (w0 * w0) * (w0 * w0) = 1 - 2 * w0 := by grind
      rw [hl, hr] at h1
      have h2 := Q.div_lt_div_of_pos_right h1 (by decide : (0 : Q) < 2)
      have h2l : (0 : Q) / 2 = 0 := by decide
      have h2r : (1 - 2 * w0) / 2 = 1 / 2 - w0 := by grind
      rw [h2l, h2r] at h2; exact Q.sub_pos.mp h2
    · intro h
      have h1 : 0 < 1 - 2 * w0 := by
        have heq : 1 - 2 * w0 = 2 * (1 / 2 - w0) := by grind
        rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr h)
      exact Q.div_pos_of_pos h1 hw2_pos
  have hγ_lt3_iff : γ < 3 ↔ 1 / 3 < w0 := by
    rw [hγ_eq]
    have hwp1 : 0 < w0 + 1 := Q.add_pos hw0 (by decide)
    constructor
    · intro h
      have h1 := Q.mul_lt_mul_of_pos_right h hw2_pos
      have hl : (1 - 2 * w0) / (w0 * w0) * (w0 * w0) = 1 - 2 * w0 := by grind
      rw [hl] at h1
      have h2 := Q.sub_pos.mpr h1
      have hfac : 3 * (w0 * w0) - (1 - 2 * w0) = (3 * w0 - 1) * (w0 + 1) := by grind
      rw [hfac] at h2
      have h3 := Q.div_lt_div_of_pos_right h2 hwp1
      have h3l : (0 : Q) / (w0 + 1) = 0 := by grind
      have h3r : (3 * w0 - 1) * (w0 + 1) / (w0 + 1) = 3 * w0 - 1 := by
        have hne : w0 + 1 ≠ 0 := Q.ne_of_gt hwp1
        grind
      rw [h3l, h3r] at h3
      have h4 := Q.div_lt_div_of_pos_right h3 (by decide : (0 : Q) < 3)
      have h4l : (0 : Q) / 3 = 0 := by decide
      have h4r : (3 * w0 - 1) / 3 = w0 - 1 / 3 := by grind
      rw [h4l, h4r] at h4; exact Q.sub_pos.mp h4
    · intro h
      have h3w : 0 < 3 * w0 - 1 := by
        have heq : 3 * w0 - 1 = 3 * (w0 - 1 / 3) := by grind
        rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr h)
      have hprod : 0 < (3 * w0 - 1) * (w0 + 1) := Q.mul_pos h3w hwp1
      have hfac : (3 * w0 - 1) * (w0 + 1) = 3 * (w0 * w0) - (1 - 2 * w0) := by grind
      rw [hfac] at hprod
      have h1 := Q.div_lt_div_of_pos_right (Q.sub_pos.mp hprod) hw2_pos
      have hr : 3 * (w0 * w0) / (w0 * w0) = 3 := by grind
      rw [hr] at h1; exact h1
  have hγ_gt_m1 : -1 < γ := by
    rw [hγ_eq]
    have hsq : 0 < (1 - w0) * (1 - w0) := Q.mul_pos h1mw_pos h1mw_pos
    have hfac : (1 - w0) * (1 - w0) = (1 - 2 * w0) - (-1) * (w0 * w0) := by grind
    rw [hfac] at hsq
    have h1 := Q.div_lt_div_of_pos_right (Q.sub_pos.mp hsq) hw2_pos
    have hl : (-1) * (w0 * w0) / (w0 * w0) = -1 := by grind
    rw [hl] at h1; exact h1
  have hγ_neg_iff : γ < 0 ↔ 1 / 2 < w0 := by
    rw [hγ_eq]
    constructor
    · intro h
      have h1 := Q.mul_lt_mul_of_pos_right h hw2_pos
      have hl : (1 - 2 * w0) / (w0 * w0) * (w0 * w0) = 1 - 2 * w0 := by grind
      have hr : (0 : Q) * (w0 * w0) = 0 := by grind
      rw [hl, hr] at h1
      have h2 := Q.sub_pos.mpr h1
      have h3 := Q.div_lt_div_of_pos_right h2 (by decide : (0 : Q) < 2)
      have h3l : (0 : Q) / 2 = 0 := by decide
      have h3r : (0 - (1 - 2 * w0)) / 2 = w0 - 1 / 2 := by grind
      rw [h3l, h3r] at h3; exact Q.sub_pos.mp h3
    · intro h
      have h1 : 0 < 2 * w0 - 1 := by
        have heq : 2 * w0 - 1 = 2 * (w0 - 1 / 2) := by grind
        rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr h)
      have h2 : 1 - 2 * w0 < 0 := by
        have hneg := Q.neg_lt_neg h1
        have hl : -(2 * w0 - 1) = 1 - 2 * w0 := by grind
        have hr : -(0 : Q) = 0 := rfl
        rw [hl, hr] at hneg; exact hneg
      have h3 := Q.div_lt_div_of_pos_right h2 hw2_pos
      have hr : (0 : Q) / (w0 * w0) = 0 := by grind
      rw [hr] at h3; exact h3
  refine ⟨?_, ?_, hgt2_iff, ?_⟩
  · exact ⟨fun ⟨h1, h2⟩ => ⟨hpos_iff.mp h1, hlt2_iff.mp h2⟩,
           fun ⟨h1, h2⟩ => ⟨hpos_iff.mpr h1, hlt2_iff.mpr h2⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ => ⟨hγ_pos_iff.mpr (hlt2_iff.mp h2), hγ_lt3_iff.mpr (hpos_iff.mp h1)⟩,
           fun ⟨h1, h2⟩ => ⟨hpos_iff.mpr (hγ_lt3_iff.mp h2), hlt2_iff.mpr (hγ_pos_iff.mp h1)⟩⟩
  · exact ⟨fun h => ⟨hγ_gt_m1, hγ_neg_iff.mpr (hgt2_iff.mp h)⟩,
           fun ⟨_, h2⟩ => hgt2_iff.mpr (hγ_neg_iff.mp h2)⟩

/-- **Theorem 3(a) (Period-4 Diamond Monodromy Factorization):**
Direct application of `Mat2Q.half_period_trace_factor_eq_L`:
`tr(H_diam) + 2 = (cHL_diam - 2) * (cVL_diam - 2)`. -/
theorem diamond_monodromy_factor (a α β γ : Q) :
    (H_diam a α β γ).tr + 2 = (cHL_diam a α β γ - 2) * (cVL_diam a α β γ - 2) := by
  unfold H_diam
  have h := Mat2Q.half_period_trace_factor_eq_L (cHL_diam a α β γ) (cVL_diam a α β γ) 1
  rw [Q.mul_one, Q.mul_one] at h
  exact h

/-- **Theorem 3(b) (Exact Poncelet Parabolicity of the Diamond Orbit on Any Ellipse):**
At $\alpha = \beta = 1, \gamma = 0$, `(H_diam a 1 1 0).tr = 2` for all $a \ne 0$. -/
theorem diamond_ellipse_parabolic (a : Q) (ha : a ≠ 0) :
    (H_diam a 1 1 0).tr = 2 := by
  have h := diamond_monodromy_factor a 1 1 0
  unfold cHL_diam cVL_diam at h
  have ha2 : a * a ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero ha)
  grind

/-- **Theorem 3(c) (Universal Wojtkowski Defocusing & Strict Hyperbolicity of the Diamond Orbit on $E_\gamma(a)$):**
For every $\gamma \in (0, 3)$ and every $a > 0$:
1. Exact Wojtkowski defocusing ratio: `1 / cHL_diam a 1 1 γ + 1 / cVL_diam a 1 1 γ = 1 / (2 * (1 + γ))`,
2. Strictly defocusing: `1 / (2 * (1 + γ)) < 1 / 2`,
3. Universally strictly hyperbolic: `2 < (H_diam a 1 1 γ).tr`. -/
theorem diamond_universally_defocusing_E (γ a : Q)
    (hγ0 : 0 < γ) (_hγ3 : γ < 3) (ha : 0 < a) :
    1 / cHL_diam a 1 1 γ + 1 / cVL_diam a 1 1 γ = 1 / (2 * (1 + γ)) ∧
    1 / (2 * (1 + γ)) < 1 / 2 ∧
    2 < (H_diam a 1 1 γ).tr := by
  have ha2_pos : 0 < a * a := Q.mul_pos ha ha
  have ha2_ne : a * a ≠ 0 := Q.ne_of_gt ha2_pos
  have ha2p1_pos : 0 < a * a + 1 := Q.add_pos ha2_pos (by decide)
  have ha2p1_ne : a * a + 1 ≠ 0 := Q.ne_of_gt ha2p1_pos
  have h1pγ_gt1 : (1 : Q) < 1 + γ := by
    have h := Q.add_lt_add_right hγ0 1
    rw [Q.zero_add, Q.add_comm] at h; exact h
  have h1pγ_pos : 0 < 1 + γ := Q.lt_trans (by decide) h1pγ_gt1
  have h1pγ_ne : 1 + γ ≠ 0 := Q.ne_of_gt h1pγ_pos
  have hratio : 1 / cHL_diam a 1 1 γ + 1 / cVL_diam a 1 1 γ = 1 / (2 * (1 + γ)) := by
    unfold cHL_diam cVL_diam
    grind
  have hdef : 1 / (2 * (1 + γ)) < 1 / 2 := by
    have h1 : (2 : Q) < 2 * (1 + γ) := by
      have h := Q.mul_lt_mul_of_pos_left h1pγ_gt1 (by decide : (0 : Q) < 2)
      rw [Q.mul_one] at h; exact h
    have h2 := Q.div_lt_div_of_pos_right h1 (Q.mul_pos (by decide : (0 : Q) < 4) h1pγ_pos)
    have hl : (2 : Q) / (4 * (1 + γ)) = 1 / (2 * (1 + γ)) := by grind
    have hr : 2 * (1 + γ) / (4 * (1 + γ)) = 1 / 2 := by grind
    rw [hl, hr] at h2; exact h2
  have hhyp : 2 < (H_diam a 1 1 γ).tr := by
    have hfac := diamond_monodromy_factor a 1 1 γ
    have hcH : 2 * (a * a) < cHL_diam a 1 1 γ - 2 := by
      unfold cHL_diam
      have h1 : 2 * (a * a + 1) < 2 * (1 + γ) * (a * a + 1) := by
        have h := Q.mul_lt_mul_of_pos_right h1pγ_gt1 (Q.mul_pos (by decide : (0 : Q) < 2) ha2p1_pos)
        have hl : (1 : Q) * (2 * (a * a + 1)) = 2 * (a * a + 1) := by grind
        have hr : (1 + γ) * (2 * (a * a + 1)) = 2 * (1 + γ) * (a * a + 1) := by grind
        rw [hl, hr] at h; exact h
      have h2 := Q.add_lt_add_right h1 (-2)
      have hl : 2 * (a * a + 1) + -2 = 2 * (a * a) := by grind
      have hr : 2 * (1 + γ) * (a * a + 1) + -2 = 2 * (1 + γ) * (a * a + 1) / (2 - 1) - 2 := by
        grind
      rw [hl, hr] at h2; exact h2
    have hcV : 2 / (a * a) < cVL_diam a 1 1 γ - 2 := by
      unfold cVL_diam
      have h1 : 2 * (a * a + 1) < 2 * (1 + γ) * (a * a + 1) := by
        have h := Q.mul_lt_mul_of_pos_right h1pγ_gt1 (Q.mul_pos (by decide : (0 : Q) < 2) ha2p1_pos)
        have hl : (1 : Q) * (2 * (a * a + 1)) = 2 * (a * a + 1) := by grind
        have hr : (1 + γ) * (2 * (a * a + 1)) = 2 * (1 + γ) * (a * a + 1) := by grind
        rw [hl, hr] at h; exact h
      have h2 := Q.div_lt_div_of_pos_right h1 ha2_pos
      have h3 := Q.add_lt_add_right h2 (-2)
      have hl : 2 * (a * a + 1) / (a * a) + -2 = 2 / (a * a) := by grind
      have hr : 2 * (1 + γ) * (a * a + 1) / (a * a) + -2 =
          2 * (1 + γ) * (a * a + 1) / (a * a * (2 - 1)) - 2 := by grind
      rw [hl, hr] at h3; exact h3
    have hprod : 4 < (cHL_diam a 1 1 γ - 2) * (cVL_diam a 1 1 γ - 2) := by
      have h2a2_pos : 0 < 2 * (a * a) := Q.mul_pos (by decide) ha2_pos
      have h2div_pos : 0 < 2 / (a * a) := Q.div_pos_of_pos (by decide) ha2_pos
      have h1 := Q.mul_lt_mul_of_pos_left hcV h2a2_pos
      have h2 := Q.mul_lt_mul_of_pos_right hcH (Q.lt_trans h2div_pos hcV)
      have h4 : 2 * (a * a) * (2 / (a * a)) = 4 := by grind
      rw [h4] at h1
      exact Q.lt_trans h1 h2
    rw [← hfac] at hprod
    have h := Q.add_lt_add_right hprod (-2)
    have hl : (4 : Q) + -2 = 2 := by decide
    have hr : (H_diam a 1 1 γ).tr + 2 + -2 = (H_diam a 1 1 γ).tr := by grind
    rw [hl, hr] at h; exact h
  exact ⟨hratio, hdef, hhyp⟩

/-- **Theorem 3(d) (Period-4 Square Orbit Quarter-Period Trace on $E_\gamma(1)$):**
`tr(Q_sq w0) = (14 * w0 - 6) / (1 - w0)` for all $w_0 \ne 1$. -/
theorem square_orbit_quarter_trace (w0 : Q) (hw : w0 ≠ 1) :
    (Q_sq w0).tr = (14 * w0 - 6) / (1 - w0) := by
  unfold Q_sq cL_sq Mat2Q.reflMat Mat2Q.flightMat Mat2Q.mul Mat2Q.tr
  have h1mw : 1 - w0 ≠ 0 := by intro h; exact hw (by grind)
  grind

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `cross_quartic_simultaneous_axis_hyperbolic` and
`diamond_universally_defocusing_E` on $E_2(1)$: $s_V = s_H = 6 > 2$,
$\operatorname{tr}(H_{\text{diam}}) = 98 > 2$, defocusing ratio $= 1/6 < 1/2$. -/
example :
    2 < sV 1 1 1 2 ∧ 2 < sH 1 1 1 2 ∧
    1 / cHL_diam 1 1 1 2 + 1 / cVL_diam 1 1 1 2 = 1 / 6 ∧
    (H_diam 1 1 1 2).tr = 98 := by
  have h1 := cross_quartic_simultaneous_axis_hyperbolic 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := diamond_universally_defocusing_E 2 1 (by decide) (by decide) (by decide)
  exact ⟨h1.1, h1.2, by rw [h2.1]; decide, by decide⟩

/-- Non-vacuity witness for `diagonal_orbit_coexistence` and `square_orbit_quarter_trace` on the
smoothed square $E_{-3/4}(1)$ at $w_0 = 2/3$: diagonal orbit is strictly hyperbolic ($s_D = 6 > 2$)
and period-4 square orbit has $\operatorname{tr}(Q_{\text{sq}}) = 10 > 2$. -/
example :
    2 < sD (2 / 3) ∧ (Q_sq (2 / 3)).tr = 10 := by
  have h1 := (diagonal_orbit_coexistence (-3 / 4) (2 / 3)
    (by decide) (by decide) (by decide)).2.2.1.mpr (by decide)
  have h2 := square_orbit_quarter_trace (2 / 3) (by decide)
  exact ⟨h1, by rw [h2]; decide⟩

/-- Non-vacuity witness for `diagonal_orbit_coexistence` on the rational pinched oval
$E_{7600/6561}(1)$ at $w_0 = 81/200$: diagonal orbit is strictly elliptic ($0 < s_D < 2$). -/
example : 0 < sD (81 / 200) ∧ sD (81 / 200) < 2 :=
  (diagonal_orbit_coexistence (7600 / 6561) (81 / 200)
    (by decide) (by decide) (by decide)).1.mpr ⟨by decide, by decide⟩

end Billiards.SmoothOvals
