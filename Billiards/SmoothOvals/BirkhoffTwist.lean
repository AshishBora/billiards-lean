/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Part V, Module 3: First Birkhoff Twist & $\alpha^{-1}$ Blow-Up (`Billiards/SmoothOvals/BirkhoffTwist.lean`)

Formalizes **Theorem 4 (Q2-A: Smoothed-Stadium Transition $\alpha \to 0^+$)**:
- Exact symmetric period-2 first Birkhoff twist coefficient
  `tau1 h k0 k2 = -(k0^2 * (1 - h * k0) + h * k2) / (8 * k0 * (1 - h * k0))`.
- `tau1_ellipse_check`: at $\alpha = 1$, recovers the exact ellipse value `-1 / (2 * a * a)`.
- `tau1_smoothed_stadium_formula`: exact rational closed form on $Q_{\alpha,1,0}(a)$:
  $$\tau_1(a, \alpha) = -\frac{a^2(\alpha^2 - 3\alpha + 3) - \alpha^3}{2 a^2 \alpha (a^2 - \alpha)}.$$
- `tau1_smoothed_stadium_neg`: strict negativity `tau1_Q a α < 0` across the ENTIRE elliptic
  regime $0 < \alpha \le 1$, $\alpha < a^2$ (zero degeneracy points!), together with the exact
  $\alpha^{-1}$ blow-up bound `tau1_Q a α ≤ -(α^2 - 3α + 3) / (2 a^2 α) ≤ -1 / (2 a^2 α)` and
  exact asymptotic decomposition `tau1_Q a α + 3 / (2 a^2 α) = (a^2(3 - α) + α^2 - 3) / (2 a^2 (a^2 - α))`.
- Kernel-checked rational witnesses for $Q_{1/2,1,0}(3/2)$, $Q_{1/10,1,0}(3/2)$, and the
  nonlinearly Moser-stable diagonal 2-bounce orbits of $E_{7600/6561}(1)$ and $E_{1584/625}(1)$!
-/

namespace Billiards.SmoothOvals

open Billiards.NoSlip

/-- Exact first Birkhoff twist coefficient of the half-period symplectic map for a $D_2$-symmetric
elliptic 2-bounce orbit of half-length $h$ and boundary curvature expansion
$\kappa(s) = k_0 + \frac{k_2}{2} s^2 + O(s^4)$. -/
def tau1 (h k0 k2 : Q) : Q :=
  -(k0 * k0 * (1 - h * k0) + h * k2) / (8 * k0 * (1 - h * k0))

/-- Second arclength derivative $k_2 = \kappa''(0)$ at $(0, \pm 1)$ of the unmixed
smoothed-stadium quartic $Q_{\alpha, 1, 0}(a) : \alpha x^2 / a^2 + y^2 + (1-\alpha) x^4 / a^4 = 1$. -/
def k2_Q (a α : Q) : Q :=
  (3 * α * α + 12 * (1 - α)) / (a * a * a * a) -
    3 * (α * α * α) / (a * a * a * a * a * a)

/-- Closed-form first Birkhoff twist $\tau_1(a, \alpha)$ at the vertical 2-bounce orbit of
$Q_{\alpha, 1, 0}(a)$. -/
def tau1_Q (a α : Q) : Q :=
  -(a * a * (α * α - 3 * α + 3) - α * α * α) / (2 * a * a * α * (a * a - α))

/-- **Theorem 4(a) (Exact Ellipse Verification):**
At $\alpha = 1$, the general formula `tau1` recovers `-1 / (2 * a * a)`. -/
theorem tau1_ellipse_check (a : Q) (ha : a ≠ 0) (ha1 : a * a ≠ 1) :
    tau1 1 (1 / (a * a)) (k2_Q a 1) = -1 / (2 * a * a) := by
  unfold tau1 k2_Q
  have ha2 : a * a ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero ha)
  have h1m : 1 - 1 / (a * a) ≠ 0 := by intro h; exact ha1 (by grind)
  grind

/-- **Theorem 4(b) (Exact Smoothed-Stadium Twist Formula):**
On $Q_{\alpha, 1, 0}(a)$ with $a \ne 0$, $\alpha \ne 0$, and $a^2 \ne \alpha$,
`tau1 1 (α / (a * a)) (k2_Q a α) = tau1_Q a α`. -/
theorem tau1_smoothed_stadium_formula (a α : Q)
    (ha : a ≠ 0) (hα : α ≠ 0) (hell : a * a - α ≠ 0) :
    tau1 1 (α / (a * a)) (k2_Q a α) = tau1_Q a α := by
  unfold tau1 k2_Q tau1_Q
  have ha2 : a * a ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero ha)
  have ha4 : a * a * a * a ≠ 0 := by
    have : a * a * a * a = (a * a) * (a * a) := by grind
    rw [this]; exact Q.ne_of_gt (Q.sq_pos_of_ne_zero ha2)
  have ha6 : a * a * a * a * a * a ≠ 0 := by
    intro h
    have : a * a * a * a * a * a = (a * a * a * a) * (a * a) := by grind
    rw [this] at h
    rcases Q.mul_eq_zero.mp h with h1 | h2
    · exact ha4 h1
    · exact ha2 h2
  have h1m : 1 - α / (a * a) ≠ 0 := by intro h; exact hell (by grind)
  let dL : Q := 8 * (α / (a * a)) * (1 - 1 * (α / (a * a)))
  let dR : Q := 2 * a * a * α * (a * a - α)
  let nL : Q := -(α / (a * a) * (α / (a * a)) * (1 - 1 * (α / (a * a))) +
      1 * ((3 * α * α + 12 * (1 - α)) / (a * a * a * a) -
        3 * (α * α * α) / (a * a * a * a * a * a)))
  let nR : Q := -(a * a * (α * α - 3 * α + 3) - α * α * α)
  have hdL : dL ≠ 0 := by
    dsimp only [dL]
    intro h
    rcases Q.mul_eq_zero.mp h with h1 | h2
    · rcases Q.mul_eq_zero.mp h1 with h8 | hdiv
      · exact (by decide : (8 : Q) ≠ 0) h8
      · exact hα (by grind)
    · exact h1m (by grind)
  have hdR : dR ≠ 0 := by
    dsimp only [dR]
    intro h
    rcases Q.mul_eq_zero.mp h with h1 | h2
    · rcases Q.mul_eq_zero.mp h1 with h3 | h4
      · rcases Q.mul_eq_zero.mp h3 with h5 | h6
        · rcases Q.mul_eq_zero.mp h5 with h2' | ha'
          · exact (by decide : (2 : Q) ≠ 0) h2'
          · exact ha ha'
        · exact ha h6
      · exact hα h4
    · exact hell h2
  change nL / dL = nR / dR
  apply Q.mul_left_cancel hdL
  apply Q.mul_left_cancel hdR
  have hL : dR * (dL * (nL / dL)) = dR * nL := by
    have : dL * (nL / dL) = nL := by grind
    rw [this]
  have hR : dR * (dL * (nR / dR)) = dL * nR := by
    have : dR * (dL * (nR / dR)) = dL * (dR * (nR / dR)) := by grind
    rw [this]
    have h' : dR * (nR / dR) = nR := by grind
    rw [h']
  rw [hL, hR]
  dsimp only [dL, dR, nL, nR]
  apply Q.mul_left_cancel ha6
  grind

/-- **Theorem 4(c) (Universal Negative Twist & $\alpha^{-1}$ Blow-Up on $Q_{\alpha, 1, 0}(a)$):**
For **every** $\alpha \in (0, 1]$ and $a^2 > \alpha$ (the entire ellipticity regime):
1. `tau1_Q a α < 0` (universal strict negativity — zero degeneracy points!),
2. Exact decomposition `tau1_Q a α = -(α * α - 3 * α + 3) / (2 * a * a * α) - 3 * (1 - α) / (2 * a * a * (a * a - α))`,
3. Global $\alpha^{-1}$ blow-up upper bound `tau1_Q a α ≤ -1 / (2 * a * a * α)`,
4. Exact leading-asymptotic residual `tau1_Q a α + 3 / (2 * a * a * α) = (a * a * (3 - α) + α * α - 3) / (2 * a * a * (a * a - α))`. -/
theorem tau1_smoothed_stadium_neg (a α : Q)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hell : α < a * a) :
    tau1_Q a α < 0 ∧
    tau1_Q a α = -(α * α - 3 * α + 3) / (2 * a * a * α) -
      3 * (1 - α) / (2 * a * a * (a * a - α)) ∧
    tau1_Q a α ≤ -1 / (2 * a * a * α) ∧
    tau1_Q a α + 3 / (2 * a * a * α) =
      (a * a * (3 - α) + α * α - 3) / (2 * a * a * (a * a - α)) := by
  have ha2_pos : 0 < a * a := Q.lt_trans hα0 hell
  have ha2_ne : a * a ≠ 0 := Q.ne_of_gt ha2_pos
  have hα_ne : α ≠ 0 := Q.ne_of_gt hα0
  have hdiff_pos : 0 < a * a - α := Q.sub_pos.mpr hell
  have hdiff_ne : a * a - α ≠ 0 := Q.ne_of_gt hdiff_pos
  have h1mα : 0 ≤ 1 - α := Q.sub_nonneg.mpr hα1
  have h2mα : 0 ≤ 2 - α := Q.sub_nonneg.mpr (Q.le_trans hα1 (by decide))
  have hquad_ge1 : 1 ≤ α * α - 3 * α + 3 := by
    have hnn : 0 ≤ (1 - α) * (2 - α) := Q.mul_nonneg h1mα h2mα
    have h := Q.add_le_add_right hnn 1
    rw [Q.zero_add] at h
    have hr : (1 - α) * (2 - α) + 1 = α * α - 3 * α + 3 := by grind
    rw [hr] at h; exact h
  have hquad_pos : 0 < α * α - 3 * α + 3 := Q.lt_of_lt_of_le (by decide) hquad_ge1
  have h2a2_pos : 0 < 2 * a * a := by
    rw [Q.mul_assoc]; exact Q.mul_pos (by decide) ha2_pos
  have hden1_pos : 0 < 2 * a * a * α := Q.mul_pos h2a2_pos hα0
  have hden2_pos : 0 < 2 * a * a * (a * a - α) := Q.mul_pos h2a2_pos hdiff_pos
  have hden1_ne : 2 * a * a * α ≠ 0 := Q.ne_of_gt hden1_pos
  have hden2_ne : 2 * a * a * (a * a - α) ≠ 0 := Q.ne_of_gt hden2_pos
  have hden_ne : 2 * a * a * α * (a * a - α) ≠ 0 := Q.ne_of_gt (Q.mul_pos hden1_pos hdiff_pos)
  have hdecomp :
      tau1_Q a α = -(α * α - 3 * α + 3) / (2 * a * a * α) -
        3 * (1 - α) / (2 * a * a * (a * a - α)) := by
    unfold tau1_Q
    apply Q.mul_left_cancel hden_ne
    have h1 : 2 * a * a * α * (a * a - α) *
        (-(a * a * (α * α - 3 * α + 3) - α * α * α) / (2 * a * a * α * (a * a - α))) =
        -(a * a * (α * α - 3 * α + 3) - α * α * α) := by grind
    have h2 : 2 * a * a * α * (a * a - α) *
        (-(α * α - 3 * α + 3) / (2 * a * a * α)) =
        (a * a - α) * -(α * α - 3 * α + 3) := by grind
    have h3 : 2 * a * a * α * (a * a - α) *
        (3 * (1 - α) / (2 * a * a * (a * a - α))) =
        α * (3 * (1 - α)) := by grind
    rw [h1, Q.mul_sub, h2, h3]; grind
  have hterm1_le : -(α * α - 3 * α + 3) / (2 * a * a * α) ≤ -1 / (2 * a * a * α) :=
    Q.div_le_div_of_pos_right (Q.neg_le_neg hquad_ge1) hden1_pos
  have hterm2_nn : 0 ≤ 3 * (1 - α) / (2 * a * a * (a * a - α)) :=
    Q.mul_nonneg (Q.mul_nonneg (by decide) h1mα) (Q.le_of_lt (Q.inv_pos_of_pos hden2_pos))
  have hblow : tau1_Q a α ≤ -1 / (2 * a * a * α) := by
    rw [hdecomp]
    have h1 : -(α * α - 3 * α + 3) / (2 * a * a * α) -
        3 * (1 - α) / (2 * a * a * (a * a - α)) ≤
        -(α * α - 3 * α + 3) / (2 * a * a * α) := by
      have h := Q.add_le_add_right (Q.neg_le_neg hterm2_nn)
        (-(α * α - 3 * α + 3) / (2 * a * a * α))
      have hl : -(3 * (1 - α) / (2 * a * a * (a * a - α))) +
          -(α * α - 3 * α + 3) / (2 * a * a * α) =
          -(α * α - 3 * α + 3) / (2 * a * a * α) -
          3 * (1 - α) / (2 * a * a * (a * a - α)) := by grind
      have hr : -(0 : Q) + -(α * α - 3 * α + 3) / (2 * a * a * α) =
          -(α * α - 3 * α + 3) / (2 * a * a * α) := by grind
      rw [hl, hr] at h; exact h
    exact Q.le_trans h1 hterm1_le
  have hneg : tau1_Q a α < 0 := by
    have hlt0 : -1 / (2 * a * a * α) < 0 := by
      have h := Q.div_lt_div_of_pos_right (by decide : (-1 : Q) < 0) hden1_pos
      have hr : (0 : Q) / (2 * a * a * α) = 0 := by grind
      rw [hr] at h; exact h
    exact Q.lt_of_le_of_lt hblow hlt0
  have hasymp :
      tau1_Q a α + 3 / (2 * a * a * α) =
        (a * a * (3 - α) + α * α - 3) / (2 * a * a * (a * a - α)) := by
    unfold tau1_Q
    apply Q.mul_left_cancel hden_ne
    have h1 : 2 * a * a * α * (a * a - α) *
        (-(a * a * (α * α - 3 * α + 3) - α * α * α) / (2 * a * a * α * (a * a - α))) =
        -(a * a * (α * α - 3 * α + 3) - α * α * α) := by grind
    have h2 : 2 * a * a * α * (a * a - α) * (3 / (2 * a * a * α)) =
        (a * a - α) * 3 := by grind
    have h3 : 2 * a * a * α * (a * a - α) *
        ((a * a * (3 - α) + α * α - 3) / (2 * a * a * (a * a - α))) =
        α * (a * a * (3 - α) + α * α - 3) := by grind
    rw [Q.left_distrib, h1, h2, h3]; grind
  exact ⟨hneg, hdecomp, hblow, hasymp⟩

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `tau1_ellipse_check` at $a = 3/2$: $\tau_1 = -2/9$. -/
example : tau1 1 (1 / ((3 / 2 : Q) * (3 / 2))) (k2_Q (3 / 2) 1) = -2 / 9 := by
  rw [tau1_ellipse_check (3 / 2) (by decide) (by decide)]; decide

/-- Non-vacuity witness for `tau1_smoothed_stadium_formula` & `tau1_smoothed_stadium_neg` on
$Q_{1/2, 1, 0}(3/2)$: $\tau_1 = -61/63 < 0$. -/
example : tau1_Q (3 / 2) (1 / 2) = -61 / 63 ∧ tau1_Q (3 / 2) (1 / 2) < 0 :=
  ⟨by decide, (tau1_smoothed_stadium_neg (3 / 2) (1 / 2)
    (by decide) (by decide) (by decide)).1⟩

/-- Non-vacuity witness for `tau1_smoothed_stadium_neg` on $Q_{1/10, 1, 0}(3/2)$:
$\tau_1 < -6$ (deep $\alpha \to 0^+$ blow-up regime). -/
example : tau1_Q (3 / 2) (1 / 10) < -6 ∧ tau1_Q (3 / 2) (1 / 10) ≤ -20 / 9 := by
  have h := (tau1_smoothed_stadium_neg (3 / 2) (1 / 10)
    (by decide) (by decide) (by decide)).2.2.1
  exact ⟨by decide, by exact Q.le_trans h (by decide)⟩

/-- Exact rational witness for Moser-stable diagonal elliptic island on $E_{7600/6561}(1)$
($h = 9/10$): $\tau_1(D) = -15380 / 6579 < 0$. -/
example :
    let h : Q := 9 / 10
    let ga : Q := 7600 / 6561
    let Am : Q := 1 - ga * (h * h) / 2
    let Ap : Q := 1 + ga * (h * h) / 2
    let c2 : Q := Am / (2 * h * Ap)
    let c4 : Q := (Ap * (c2 * c2) + (ga / 4) * ((1 + 2 * h * c2) * (1 + 2 * h * c2))) / (2 * h * Ap)
    tau1 h (2 * c2) (24 * (c4 - c2 * c2 * c2)) = -15380 / 6579 := by
  decide

/-- Exact rational witness for Moser-stable diagonal elliptic island on $E_{1584/625}(1)$
($h = 5/6$): $\tau_1(D) = -1884 / 235 < 0$. -/
example :
    let h : Q := 5 / 6
    let ga : Q := 1584 / 625
    let Am : Q := 1 - ga * (h * h) / 2
    let Ap : Q := 1 + ga * (h * h) / 2
    let c2 : Q := Am / (2 * h * Ap)
    let c4 : Q := (Ap * (c2 * c2) + (ga / 4) * ((1 + 2 * h * c2) * (1 + 2 * h * c2))) / (2 * h * Ap)
    tau1 h (2 * c2) (24 * (c4 - c2 * c2 * c2)) = -1884 / 235 := by
  decide

end Billiards.SmoothOvals
