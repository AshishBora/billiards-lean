/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Part V, Module 1: Exact Global Strict Convexity of Quartic Ovals (`Billiards/SmoothOvals/Convexity.lean`)

Formalizes **Theorem 1** for the unified $D_2$-symmetric quartic oval family
$$Q_{\alpha,\beta,\gamma}(a) : \quad \alpha u + \beta v + (1-\alpha) u^2 + (1-\beta) v^2 + \gamma u v = 1$$
with $u = x^2 / a^2 \ge 0$, $v = y^2 \ge 0$:
1. **Unmixed Smoothed-Stadium Family $Q_{\alpha,\beta,0}(a)$:**
   For all $\alpha, \beta \in (0, 1]$ and $(u, v)$ on the curve ($u, v \ge 0$), the curvature
   numerator satisfies `α * β ≤ K_Q α β u v` and `0 < K_Q α β u v` (`quartic_stadium_strict_convex`),
   and the squared gradient is strictly positive (`quartic_stadium_grad_pos`).
2. **Cross-Term Quartic Family $E_\gamma(a) = Q_{1,1,\gamma}(a)$:**
   The curvature numerator factors identically as `K_E γ u v = (1 + γ * u) * (1 + γ * v) * (1 - 3 * γ * u * v)`
   (`K_E_eq_general`), and $E_\gamma(a)$ is strictly convex everywhere on $[0, 1]^2$ **if and only if**
   `-1 < γ ∧ γ < 3` (`cross_quartic_strict_convex_iff`), proved with zero square roots!
-/

namespace Billiards.SmoothOvals

open Billiards.NoSlip

/-- Partial derivative $G_u$ for the unmixed quartic $Q_{\alpha,\beta,0}(a)$. -/
def Gu_Q (α u : Q) : Q := α + 2 * (1 - α) * u

/-- Partial derivative $G_v$ for the unmixed quartic $Q_{\alpha,\beta,0}(a)$. -/
def Gv_Q (β v : Q) : Q := β + 2 * (1 - β) * v

/-- Polynomial curvature numerator $K(u, v)$ for the unmixed quartic $Q_{\alpha,\beta,0}(a)$:
$G_u G_v (u G_u + v G_v) + 2 u v (G_{uu} G_v^2 + G_{vv} G_u^2)$ with $G_{uu} = 2(1-\alpha)$,
$G_{vv} = 2(1-\beta)$, $G_{uv} = 0$. -/
def K_Q (α β u v : Q) : Q :=
  let gu := Gu_Q α u
  let gv := Gv_Q β v
  gu * gv * (u * gu + v * gv) + 2 * u * v * (2 * (1 - α) * (gv * gv) + 2 * (1 - β) * (gu * gu))

/-- Reduced squared gradient $\frac{u}{a^2} G_u^2 + v G_v^2$ for $Q_{\alpha,\beta,0}(a)$. -/
def gradSq_Q (a α β u v : Q) : Q :=
  u * (Gu_Q α u * Gu_Q α u) / (a * a) + v * (Gv_Q β v * Gv_Q β v)

/-- Factored curvature numerator for the cross-term quartic $E_\gamma(a) : u + v + \gamma u v = 1$. -/
def K_E (γ u v : Q) : Q :=
  (1 + γ * u) * (1 + γ * v) * (1 - 3 * γ * u * v)

/-- On $E_\gamma(a)$ ($u + v + \gamma u v = 1$), the general curvature numerator formula
$G_u G_v (u G_u + v G_v) - 4 \gamma u v G_u G_v$ (with $G_u = 1 + \gamma v$, $G_v = 1 + \gamma u$,
$G_{uu} = G_{vv} = 0$, $G_{uv} = \gamma$) equals `K_E γ u v` identically. -/
theorem K_E_eq_general (γ u v : Q) (hcurve : u + v + γ * u * v = 1) :
    let gu := 1 + γ * v
    let gv := 1 + γ * u
    gu * gv * (u * gu + v * gv) + 2 * u * v * (0 - 2 * γ * gu * gv + 0) = K_E γ u v := by
  intro gu gv
  unfold K_E
  grind

/-- **Theorem 1(a) (Global Strict Convexity of $Q_{\alpha,\beta,0}(a)$):**
For all $\alpha, \beta \in (0, 1]$ and boundary points $(u, v)$ with $u, v \ge 0$ satisfying
$\alpha u + \beta v + (1 - \alpha) u^2 + (1 - \beta) v^2 = 1$, the curvature numerator satisfies
`α * β ≤ K_Q α β u v` and `0 < K_Q α β u v`. -/
theorem quartic_stadium_strict_convex (α β u v : Q)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcurve : α * u + β * v + (1 - α) * u * u + (1 - β) * v * v = 1) :
    α * β ≤ K_Q α β u v ∧ 0 < K_Q α β u v := by
  have h1mα : 0 ≤ 1 - α := Q.sub_nonneg.mpr hα1
  have h1mβ : 0 ≤ 1 - β := Q.sub_nonneg.mpr hβ1
  have hgu_ge : α ≤ Gu_Q α u := by
    unfold Gu_Q
    have hterm : 0 ≤ 2 * (1 - α) * u :=
      Q.mul_nonneg (Q.mul_nonneg (by decide) h1mα) hu
    have h := Q.add_le_add_right hterm α
    rw [Q.zero_add, Q.add_comm] at h
    exact h
  have hgv_ge : β ≤ Gv_Q β v := by
    unfold Gv_Q
    have hterm : 0 ≤ 2 * (1 - β) * v :=
      Q.mul_nonneg (Q.mul_nonneg (by decide) h1mβ) hv
    have h := Q.add_le_add_right hterm β
    rw [Q.zero_add, Q.add_comm] at h
    exact h
  have hgu_pos : 0 < Gu_Q α u := Q.lt_of_lt_of_le hα0 hgu_ge
  have hgv_pos : 0 < Gv_Q β v := Q.lt_of_lt_of_le hβ0 hgv_ge
  have heuler : u * Gu_Q α u + v * Gv_Q β v = 1 + (1 - α) * (u * u) + (1 - β) * (v * v) := by
    unfold Gu_Q Gv_Q; grind
  have heuler_ge : 1 ≤ u * Gu_Q α u + v * Gv_Q β v := by
    rw [heuler]
    have ht1 : 0 ≤ (1 - α) * (u * u) := Q.mul_nonneg h1mα (Q.sq_nonneg u)
    have ht2 : 0 ≤ (1 - β) * (v * v) := Q.mul_nonneg h1mβ (Q.sq_nonneg v)
    have h12 : 0 ≤ (1 - α) * (u * u) + (1 - β) * (v * v) := Q.add_nonneg ht1 ht2
    have h := Q.add_le_add_right h12 1
    rw [Q.zero_add] at h
    have heq : (1 - α) * (u * u) + (1 - β) * (v * v) + 1 =
        1 + (1 - α) * (u * u) + (1 - β) * (v * v) := by grind
    rw [heq] at h; exact h
  have hprod_ge : α * β ≤ Gu_Q α u * Gv_Q β v := by
    have h1 := Q.mul_le_mul_of_nonneg_right hgu_ge (Q.le_of_lt hβ0)
    have h2 := Q.mul_le_mul_of_nonneg_left hgv_ge (Q.le_of_lt hgu_pos)
    exact Q.le_trans h1 h2
  have hterm1_ge : α * β ≤ Gu_Q α u * Gv_Q β v * (u * Gu_Q α u + v * Gv_Q β v) := by
    have h1 := Q.mul_le_mul_of_nonneg_left heuler_ge
      (Q.le_of_lt (Q.mul_pos hgu_pos hgv_pos))
    rw [Q.mul_one] at h1
    exact Q.le_trans hprod_ge h1
  have hterm2_nonneg :
      0 ≤ 2 * u * v * (2 * (1 - α) * (Gv_Q β v * Gv_Q β v) +
        2 * (1 - β) * (Gu_Q α u * Gu_Q α u)) := by
    have h2uv : 0 ≤ 2 * u * v := Q.mul_nonneg (Q.mul_nonneg (by decide) hu) hv
    have ha' : 0 ≤ 2 * (1 - α) * (Gv_Q β v * Gv_Q β v) :=
      Q.mul_nonneg (Q.mul_nonneg (by decide) h1mα) (Q.sq_nonneg _)
    have hb' : 0 ≤ 2 * (1 - β) * (Gu_Q α u * Gu_Q α u) :=
      Q.mul_nonneg (Q.mul_nonneg (by decide) h1mβ) (Q.sq_nonneg _)
    exact Q.mul_nonneg h2uv (Q.add_nonneg ha' hb')
  have hK_ge : α * β ≤ K_Q α β u v := by
    unfold K_Q
    dsimp only
    have h := Q.add_le_add_right hterm2_nonneg (Gu_Q α u * Gv_Q β v * (u * Gu_Q α u + v * Gv_Q β v))
    rw [Q.zero_add] at h
    rw [Q.add_comm (2 * u * v * _)] at h
    exact Q.le_trans hterm1_ge h
  exact ⟨hK_ge, Q.lt_of_lt_of_le (Q.mul_pos hα0 hβ0) hK_ge⟩

/-- **Theorem 1(a') (Non-Vanishing Gradient of $Q_{\alpha,\beta,0}(a)$):**
For all $a \ne 0$, $\alpha, \beta \in (0, 1]$, and $(u, v)$ on $Q_{\alpha,\beta,0}(a)$ with
$u, v \ge 0$, the reduced squared gradient is strictly positive. -/
theorem quartic_stadium_grad_pos (a α β u v : Q)
    (ha : a ≠ 0) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcurve : α * u + β * v + (1 - α) * u * u + (1 - β) * v * v = 1) :
    0 < gradSq_Q a α β u v := by
  have h1mα : 0 ≤ 1 - α := Q.sub_nonneg.mpr hα1
  have h1mβ : 0 ≤ 1 - β := Q.sub_nonneg.mpr hβ1
  have hgu_pos : 0 < Gu_Q α u := by
    unfold Gu_Q
    have h := Q.add_le_add_right (Q.mul_nonneg (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) h1mα) hu) α
    rw [Q.zero_add, Q.add_comm] at h
    exact Q.lt_of_lt_of_le hα0 h
  have hgv_pos : 0 < Gv_Q β v := by
    unfold Gv_Q
    have h := Q.add_le_add_right (Q.mul_nonneg (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) h1mβ) hv) β
    rw [Q.zero_add, Q.add_comm] at h
    exact Q.lt_of_lt_of_le hβ0 h
  have ha2_pos : 0 < a * a := Q.sq_pos_of_ne_zero ha
  have ht1_nn : 0 ≤ u * (Gu_Q α u * Gu_Q α u) / (a * a) :=
    Q.mul_nonneg (Q.mul_nonneg hu (Q.sq_nonneg _)) (Q.le_of_lt (Q.inv_pos_of_pos ha2_pos))
  have ht2_nn : 0 ≤ v * (Gv_Q β v * Gv_Q β v) := Q.mul_nonneg hv (Q.sq_nonneg _)
  unfold gradSq_Q
  by_cases hu0 : u = 0
  · subst hu0
    have hv_ne : v ≠ 0 := by
      intro hv0; subst hv0
      have h01 : (0 : Q) = 1 := by grind
      exact absurd h01 (by decide)
    have hv_pos : 0 < v := by
      rw [Q.pos_iff]; rw [Q.nonneg_iff] at hv
      have hne := Q.ne_zero_iff.mp hv_ne; omega
    have ht2_pos : 0 < v * (Gv_Q β v * Gv_Q β v) :=
      Q.mul_pos hv_pos (Q.mul_pos hgv_pos hgv_pos)
    have h := Q.add_le_add_right ht1_nn (v * (Gv_Q β v * Gv_Q β v))
    rw [Q.zero_add] at h
    exact Q.lt_of_lt_of_le ht2_pos h
  · have hu_pos : 0 < u := by
      rw [Q.pos_iff]; rw [Q.nonneg_iff] at hu
      have hne := Q.ne_zero_iff.mp hu0; omega
    have ht1_pos : 0 < u * (Gu_Q α u * Gu_Q α u) / (a * a) :=
      Q.div_pos_of_pos (Q.mul_pos hu_pos (Q.mul_pos hgu_pos hgu_pos)) ha2_pos
    have h := Q.add_le_add_right ht2_nn (u * (Gu_Q α u * Gu_Q α u) / (a * a))
    rw [Q.zero_add, Q.add_comm] at h
    exact Q.lt_of_lt_of_le ht1_pos h

/-- Helper: Strict positivity of `K_E γ u v` for $\gamma \in (0, 3)$ (zero-sqrt proof via
$(1 - \gamma w)^2 - 4 w = (u - v)^2 \ge 0$). -/
theorem cross_quartic_strict_convex_pos (γ u v : Q)
    (hγ0 : 0 < γ) (hγ3 : γ < 3) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcurve : u + v + γ * u * v = 1) :
    0 < K_E γ u v := by
  have hgu : 0 < 1 + γ * u := by
    have h := Q.add_le_add_right (Q.mul_nonneg (Q.le_of_lt hγ0) hu) 1
    rw [Q.zero_add, Q.add_comm] at h
    exact Q.lt_of_lt_of_le (by decide) h
  have hgv : 0 < 1 + γ * v := by
    have h := Q.add_le_add_right (Q.mul_nonneg (Q.le_of_lt hγ0) hv) 1
    rw [Q.zero_add, Q.add_comm] at h
    exact Q.lt_of_lt_of_le (by decide) h
  have h3 : 0 < 1 - 3 * γ * u * v := by
    by_cases hlt : 0 < 1 - 3 * γ * u * v
    · exact hlt
    · exfalso
      have hge : 1 ≤ 3 * γ * u * v := by
        have hle : 1 - 3 * γ * u * v ≤ 0 := by
          rw [Q.lt_def] at hlt; rw [Q.le_def]; simp only [Q.zero_num, Q.zero_den] at hlt ⊢; omega
        have h := Q.add_le_add_right hle (3 * γ * u * v)
        have hl : 1 - 3 * γ * u * v + 3 * γ * u * v = 1 := by grind
        have hr : (0 : Q) + 3 * γ * u * v = 3 * γ * u * v := by grind
        rw [hl, hr] at h; exact h
      -- From 1 ≤ 3γw and 1 - γw = u + v ≥ 0, we have 1 - γw ≤ 2/3, so (1 - γw)^2 ≤ 4/9.
      have hsum_nn : 0 ≤ 1 - γ * (u * v) := by
        have heq : 1 - γ * (u * v) = u + v := by grind
        rw [heq]; exact Q.add_nonneg hu hv
      have hsum_ub : 1 - γ * (u * v) ≤ 2 / 3 := by
        have h1 : 3 * (1 - γ * (u * v)) ≤ 2 := by
          have hsub : 0 ≤ 2 - 3 * (1 - γ * (u * v)) := by
            have heq : 2 - 3 * (1 - γ * (u * v)) = 3 * γ * u * v - 1 := by grind
            rw [heq]; exact Q.sub_nonneg.mpr hge
          exact Q.sub_nonneg.mp hsub
        have h2 := Q.div_le_div_of_pos_right h1 (by decide : (0 : Q) < 3)
        have hl : 3 * (1 - γ * (u * v)) / 3 = 1 - γ * (u * v) := by grind
        rw [hl] at h2; exact h2
      have hsq_ub : (1 - γ * (u * v)) * (1 - γ * (u * v)) ≤ 4 / 9 := by
        have h1 := Q.mul_le_mul_of_nonneg_left hsum_ub hsum_nn
        have h2 := Q.mul_le_mul_of_nonneg_right hsum_ub (by decide : (0 : Q) ≤ 2 / 3)
        have h3' := Q.le_trans h1 h2
        have h49 : (2 / 3 : Q) * (2 / 3) = 4 / 9 := by decide
        rw [h49] at h3'; exact h3'
      -- Also 4uv ≤ (u + v)^2 = (1 - γuv)^2
      have h4w_le : 4 * (u * v) ≤ (1 - γ * (u * v)) * (1 - γ * (u * v)) := by
        have hdiff : (1 - γ * (u * v)) * (1 - γ * (u * v)) - 4 * (u * v) = (u - v) * (u - v) := by
          grind
        exact Q.sub_nonneg.mp (hdiff ▸ Q.sq_nonneg (u - v))
      have h4w_ub : 4 * (u * v) ≤ 4 / 9 := Q.le_trans h4w_le hsq_ub
      -- Multiply 4uv ≤ 4/9 by 3γ > 0 and compare with 4 ≤ 12γuv
      have h12_le : 12 * γ * (u * v) ≤ 4 / 3 * γ := by
        have h := Q.mul_le_mul_of_nonneg_left h4w_ub (Q.le_of_lt (Q.mul_pos (by decide : (0 : Q) < 3) hγ0))
        have hl : 3 * γ * (4 * (u * v)) = 12 * γ * (u * v) := by grind
        have hr : 3 * γ * (4 / 9) = 4 / 3 * γ := by grind
        rw [hl, hr] at h; exact h
      have h4_le : 4 ≤ 12 * γ * (u * v) := by
        have h := Q.mul_le_mul_of_nonneg_left hge (by decide : (0 : Q) ≤ 4)
        have hl : (4 : Q) * 1 = 4 := by decide
        have hr : 4 * (3 * γ * u * v) = 12 * γ * (u * v) := by grind
        rw [hl, hr] at h; exact h
      have h4_lt : 4 / 3 * γ < 4 := by
        have h := Q.mul_lt_mul_of_pos_left hγ3 (by decide : (0 : Q) < 4 / 3)
        have hr : (4 / 3 : Q) * 3 = 4 := by decide
        rw [hr] at h; exact h
      have hcontra : (4 : Q) < 4 := Q.lt_of_le_of_lt (Q.le_trans h4_le h12_le) h4_lt
      exact Q.ne_of_lt hcontra rfl
  unfold K_E
  exact Q.mul_pos (Q.mul_pos hgu hgv) h3

/-- Helper: Strict positivity of `K_E γ u v` for $\gamma \in (-1, 0]$ on $u, v \in [0, 1]$. -/
theorem cross_quartic_strict_convex_neg (γ u v : Q)
    (hγm1 : -1 < γ) (hγ0 : γ ≤ 0) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < K_E γ u v := by
  have hnegγ : 0 ≤ -γ := by
    have h := Q.neg_le_neg hγ0; rw [show -(0 : Q) = 0 from rfl] at h; exact h
  have h1pγ : 0 < 1 + γ := by
    have h := Q.add_lt_add_right hγm1 1
    have hl : (-1 : Q) + 1 = 0 := by decide
    have hr : γ + 1 = 1 + γ := by grind
    rw [hl, hr] at h; exact h
  have hgu : 0 < 1 + γ * u := by
    have h1 := Q.mul_le_mul_of_nonneg_left hu1 hnegγ
    rw [Q.mul_one] at h1
    have h2 := Q.neg_le_neg h1
    have hl : -(-γ) = γ := by grind
    have hr : -(-γ * u) = γ * u := by grind
    rw [hl, hr] at h2
    have h3 := Q.add_le_add_right h2 1
    have hl' : γ + 1 = 1 + γ := by grind
    have hr' : γ * u + 1 = 1 + γ * u := by grind
    rw [hl', hr'] at h3
    exact Q.lt_of_lt_of_le h1pγ h3
  have hgv : 0 < 1 + γ * v := by
    have h1 := Q.mul_le_mul_of_nonneg_left hv1 hnegγ
    rw [Q.mul_one] at h1
    have h2 := Q.neg_le_neg h1
    have hl : -(-γ) = γ := by grind
    have hr : -(-γ * v) = γ * v := by grind
    rw [hl, hr] at h2
    have h3 := Q.add_le_add_right h2 1
    have hl' : γ + 1 = 1 + γ := by grind
    have hr' : γ * v + 1 = 1 + γ * v := by grind
    rw [hl', hr'] at h3
    exact Q.lt_of_lt_of_le h1pγ h3
  have h3 : 0 < 1 - 3 * γ * u * v := by
    have hnn : 0 ≤ 3 * (-γ) * (u * v) :=
      Q.mul_nonneg (Q.mul_nonneg (by decide) hnegγ) (Q.mul_nonneg hu0 hv0)
    have h := Q.add_le_add_right hnn 1
    rw [Q.zero_add] at h
    have hr : 3 * (-γ) * (u * v) + 1 = 1 - 3 * γ * u * v := by grind
    rw [hr] at h
    exact Q.lt_of_lt_of_le (by decide) h
  unfold K_E
  exact Q.mul_pos (Q.mul_pos hgu hgv) h3

/-- **Theorem 1(b) (Sharp Global Strict Convexity Characterization of $E_\gamma(a)$):**
The cross-term quartic oval $E_\gamma(a)$ has strictly positive curvature numerator everywhere
on its oval branch $u, v \in [0, 1]$ **if and only if** `-1 < γ ∧ γ < 3`.
Both sharpness directions use explicit rational witnesses: $(u, v) = (1, 0)$ for $\gamma \le -1$,
and $(u, v) = (1/3,\; 2/(3 + \gamma))$ for $\gamma \ge 3$! -/
theorem cross_quartic_strict_convex_iff (γ : Q) :
    (-1 < γ ∧ γ < 3) ↔
    (∀ u v : Q, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → u + v + γ * u * v = 1 → 0 < K_E γ u v) := by
  constructor
  · rintro ⟨hγm1, hγ3⟩ u v hu0 hu1 hv0 hv1 hcurve
    by_cases hγ0 : 0 < γ
    · exact cross_quartic_strict_convex_pos γ u v hγ0 hγ3 hu0 hv0 hcurve
    · have hle : γ ≤ 0 := by
        rw [Q.lt_def] at hγ0; rw [Q.le_def]; simp only [Q.zero_num, Q.zero_den] at hγ0 ⊢; omega
      exact cross_quartic_strict_convex_neg γ u v hγm1 hle hu0 hu1 hv0 hv1
  · intro hall
    constructor
    · -- Witness (u, v) = (1, 0): K_E γ 1 0 = 1 + γ > 0 → -1 < γ
      have h10 := hall 1 0 (by decide) (by decide) (by decide) (by decide) (by grind)
      unfold K_E at h10
      have heq : (1 + γ * 1) * (1 + γ * 0) * (1 - 3 * γ * 1 * 0) = 1 + γ := by grind
      rw [heq] at h10
      have h := Q.add_lt_add_right h10 (-1)
      have hl : (0 : Q) + -1 = -1 := by decide
      have hr : 1 + γ + -1 = γ := by grind
      rw [hl, hr] at h; exact h
    · -- Witness (u, v) = (1/3, 2/(3 + γ)) when 3 ≤ γ: K_E ≤ 0, contradiction!
      by_cases hlt : γ < 3
      · exact hlt
      · exfalso
        have hge3 : (3 : Q) ≤ γ := by
          rw [Q.lt_def] at hlt; rw [Q.le_def]; omega
        have h3pγ_pos : 0 < 3 + γ :=
          Q.lt_of_lt_of_le (by decide : (0 : Q) < 6) (by
            have h := Q.add_le_add_right hge3 3
            have hl : (3 : Q) + 3 = 6 := by decide
            have hr : γ + 3 = 3 + γ := by grind
            rw [hl, hr] at h; exact h)
        have h3pγ_ne : 3 + γ ≠ 0 := Q.ne_of_gt h3pγ_pos
        let u0 : Q := 1 / 3
        let v0 : Q := 2 / (3 + γ)
        have hv0_nn : 0 ≤ v0 := Q.le_of_lt (Q.div_pos_of_pos (by decide) h3pγ_pos)
        have hv0_le1 : v0 ≤ 1 := by
          have h2le : (2 : Q) ≤ 3 + γ := Q.le_trans (by decide : (2 : Q) ≤ 6) (by
            have h := Q.add_le_add_right hge3 3
            have hl : (3 : Q) + 3 = 6 := by decide
            have hr : γ + 3 = 3 + γ := by grind
            rw [hl, hr] at h; exact h)
          have h := Q.div_le_div_of_pos_right h2le h3pγ_pos
          have hr : (3 + γ) / (3 + γ) = 1 := Q.div_self h3pγ_ne
          rw [hr] at h; exact h
        have hcurve0 : u0 + v0 + γ * u0 * v0 = 1 := by
          dsimp only [u0, v0]; grind
        have hpos := hall u0 v0 (by decide) (by decide) hv0_nn hv0_le1 hcurve0
        unfold K_E at hpos
        have hγ_pos : 0 < γ := Q.lt_of_lt_of_le (by decide) hge3
        have hf1 : 0 < 1 + γ * u0 := by
          have h := Q.add_le_add_right (Q.mul_nonneg (Q.le_of_lt hγ_pos) (by decide : (0 : Q) ≤ u0)) 1
          rw [Q.zero_add, Q.add_comm] at h; exact Q.lt_of_lt_of_le (by decide) h
        have hf2 : 0 < 1 + γ * v0 := by
          have h := Q.add_le_add_right (Q.mul_nonneg (Q.le_of_lt hγ_pos) hv0_nn) 1
          rw [Q.zero_add, Q.add_comm] at h; exact Q.lt_of_lt_of_le (by decide) h
        have hf3_le : 1 - 3 * γ * u0 * v0 ≤ 0 := by
          have heq : 1 - 3 * γ * u0 * v0 = (3 - γ) / (3 + γ) := by
            dsimp only [u0, v0]; grind
          rw [heq]
          have h3mγ : 3 - γ ≤ 0 := by
            have h := Q.sub_nonneg.mpr hge3
            have hneg := Q.neg_le_neg h
            have hl : -(γ - 3) = 3 - γ := by grind
            have hr : -(0 : Q) = 0 := rfl
            rw [hl, hr] at hneg; exact hneg
          have h := Q.div_le_div_of_pos_right h3mγ h3pγ_pos
          have hr : (0 : Q) / (3 + γ) = 0 := by grind
          rw [hr] at h; exact h
        have hK_le : (1 + γ * u0) * (1 + γ * v0) * (1 - 3 * γ * u0 * v0) ≤ 0 := by
          have h := Q.mul_le_mul_of_nonneg_left hf3_le (Q.le_of_lt (Q.mul_pos hf1 hf2))
          rw [Q.mul_zero] at h; exact h
        exact Q.ne_of_lt (Q.lt_of_lt_of_le hpos hK_le) rfl

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `quartic_stadium_strict_convex`: on $Q_{1/10, 1, 0}(3/2)$ at the
exact boundary point $(u, v) = (1, 0)$, `1/10 ≤ K_Q (1/10) 1 1 0` and `0 < K_Q (1/10) 1 1 0`. -/
example : (1 / 10 : Q) * 1 ≤ K_Q (1 / 10) 1 1 0 ∧ 0 < K_Q (1 / 10) 1 1 0 :=
  quartic_stadium_strict_convex (1 / 10) 1 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `cross_quartic_strict_convex_iff` on $E_2(1)$ at the exact rational
boundary point $(u, v) = (1/4, 1/2)$: $1/4 + 1/2 + 2(1/8) = 1$ and $K_E(2, 1/4, 1/2) = 3/4 > 0$. -/
example : 0 < K_E 2 (1 / 4) (1 / 2) ∧ K_E 2 (1 / 4) (1 / 2) = 3 / 4 :=
  ⟨(cross_quartic_strict_convex_iff 2).mp ⟨by decide, by decide⟩ (1 / 4) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide), by decide⟩

/-- Non-vacuity witness for `cross_quartic_strict_convex_iff` on the smoothed square $E_{-3/4}(1)$
at the exact diagonal point $(u, v) = (2/3, 2/3)$: $K_E(-3/4, 2/3, 2/3) = 1/2 > 0$. -/
example : 0 < K_E (-3 / 4) (2 / 3) (2 / 3) :=
  (cross_quartic_strict_convex_iff (-3 / 4)).mp ⟨by decide, by decide⟩ (2 / 3) (2 / 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Billiards.SmoothOvals
