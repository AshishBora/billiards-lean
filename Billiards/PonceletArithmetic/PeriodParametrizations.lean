/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.PonceletArithmetic.BilliardTwist

/-!
# Theorem 3: Complete Genus-0 Rational Parametrizations & `T_{a²}`-Branch Impossibilities

Formalizes:
1. Exact doubling coordinate identities on `twistedCurve p`:
   `U(2 P̃₀) - D r = Q_r(a², λ)² / 4` (equivalently `x(2 P₀) - r = -Q_r(a², λ)² / (4 a² λ)`)
   for `r ∈ {a², 1, λ}`;
2. Exact group-law closure characterizations for `2 P̃₀ = T_r`, `3 P̃₀ = O`, `3 P̃₀ = T_r`,
   and `4 P̃₀ = T_r`;
3. All **8** explicit genus-0 rational parametrizations proved to satisfy the exact
   group-law closure equations on `twistedCurve`:
   - `N3_ell_closure` (`3 P̃₀ = T̃_λ`)
   - `N4_ell_closure` (`2 P̃₀ = T̃_λ`)
   - `N4_hyp_closure` (`2 P̃₀ = T̃₁`)
   - `N6_ell_closure` (`3 P̃₀ = O`)
   - `N6_hyp1_closure` (`3 P̃₀ = O`)
   - `N6_hyp2_closure` (`3 P̃₀ = T̃₁`)
   - `N8_ell_closure` (`4 P̃₀ = T̃_λ`)
   - `N8_hyp_closure` (`4 P̃₀ = T̃₁`)
4. Non-existence of all three `T_{a²}`-branches (`no_Ta2_branch_2`, `no_Ta2_branch_3`,
   `no_Ta2_branch_4`) on the physical domain `0 < λ < a²`, `a² > 1`;
5. Concrete kernel-checked `example` witnesses for all 8 branches.
-/

namespace Billiards.PonceletArithmetic

open Billiards.NoSlip
open ConfocalParams

-- ============================================================================
-- Exact Doubling Polynomials & Coordinates of `2 P̃₀`
-- ============================================================================

/-- Doubling polynomial for `r = a²`: `Q_{a²} = a² + (a² - 1) λ`. -/
def Q_a2 (p : ConfocalParams) : Q := p.a2 + (p.a2 - 1) * p.lam

/-- Doubling polynomial for `r = 1`: `Q₁ = a² λ - a² - λ`. -/
def Q_1 (p : ConfocalParams) : Q := p.a2 * p.lam - p.a2 - p.lam

/-- Doubling polynomial for `r = λ`: `Q_λ = a² - λ (a² + 1)`. -/
def Q_lam (p : ConfocalParams) : Q := p.a2 - p.lam * (p.a2 + 1)

/-- Tangent slope at `P̃₀ = (0, D²)` on `twistedCurve p`: `m₀ = (a² + a² λ + λ) / 2`. -/
def m0_P0 (p : ConfocalParams) : Q := (p.a2 + p.a2 * p.lam + p.lam) / 2

/-- `U`-coordinate of `2 P̃₀` on `twistedCurve p`. -/
def U2_P0 (p : ConfocalParams) : Q :=
  m0_P0 p * m0_P0 p + p.D * (p.a2 + 1 + p.lam)

/-- `V`-coordinate of `2 P̃₀` on `twistedCurve p`. -/
def V2_P0 (p : ConfocalParams) : Q :=
  -(m0_P0 p * U2_P0 p) - p.D * p.D

theorem m0_P0_eq_slope (p : ConfocalParams) :
    (twistedCurve p).deriv 0 / (2 * (p.D * p.D)) = m0_P0 p := by
  simp only [twistedCurve, SplitCurve.deriv, m0_P0]
  have hD : p.D ≠ 0 := p.D_ne_zero
  have h2D2 : (2 : Q) * (p.D * p.D) ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h2 | hD2
    · exact absurd h2 (by decide)
    · rcases Q.mul_eq_zero.mp hD2 with h0 | h0 <;> exact hD h0
  grind

/-- Explicit affine coordinates of `double (P0_tilde p)`. -/
theorem double_P0_eq (p : ConfocalParams) :
    ∃ h_on : V2_P0 p * V2_P0 p = (twistedCurve p).rhs (U2_P0 p),
      SplitCurve.Point.double (P0_tilde p) = .affine (U2_P0 p) (V2_P0 p) h_on := by
  have hy : p.D * p.D ≠ 0 := p.P0_tilde_y_ne_zero
  have hm := m0_P0_eq_slope p
  have hx : ((twistedCurve p).deriv 0 / (2 * (p.D * p.D))) *
      ((twistedCurve p).deriv 0 / (2 * (p.D * p.D))) +
      (twistedCurve p).rootSum - 2 * 0 = U2_P0 p := by
    rw [hm]; simp only [twistedCurve, SplitCurve.rootSum, U2_P0]; grind
  have hvy : ((twistedCurve p).deriv 0 / (2 * (p.D * p.D))) *
      (0 - (((twistedCurve p).deriv 0 / (2 * (p.D * p.D))) *
        ((twistedCurve p).deriv 0 / (2 * (p.D * p.D))) +
        (twistedCurve p).rootSum - 2 * 0)) - p.D * p.D = V2_P0 p := by
    rw [hx, hm]; simp only [V2_P0]; grind
  have h_on_raw : V2_P0 p * V2_P0 p = (twistedCurve p).rhs (U2_P0 p) := by
    simp only [twistedCurve, SplitCurve.rhs, V2_P0, U2_P0, m0_P0, D]; grind
  refine ⟨h_on_raw, ?_⟩
  simp only [P0_tilde, SplitCurve.Point.double, hy, ↓reduceDIte]
  exact SplitCurve.Point.affine_inj hx hvy

/-- Exact doubling coordinate shift for `r = a²`: `U(2 P̃₀) - D a² = Q_{a²}² / 4`. -/
theorem double_P0_U_sub_Da2 (p : ConfocalParams) :
    U2_P0 p - p.D * p.a2 = (Q_a2 p * Q_a2 p) / 4 := by
  simp only [U2_P0, m0_P0, Q_a2, D]; grind

/-- Exact doubling coordinate shift for `r = 1`: `U(2 P̃₀) - D = Q₁² / 4`. -/
theorem double_P0_U_sub_D (p : ConfocalParams) :
    U2_P0 p - p.D = (Q_1 p * Q_1 p) / 4 := by
  simp only [U2_P0, m0_P0, Q_1, D]; grind

/-- Exact doubling coordinate shift for `r = λ`: `U(2 P̃₀) - D λ = Q_λ² / 4`. -/
theorem double_P0_U_sub_Dlam (p : ConfocalParams) :
    U2_P0 p - p.D * p.lam = (Q_lam p * Q_lam p) / 4 := by
  simp only [U2_P0, m0_P0, Q_lam, D]; grind

/-- Untwisted doubling coordinate identity:
`U(2 P̃₀) / D - λ = -Q_λ² / (4 a² λ)`. -/
theorem double_P0_x_sub_lam (p : ConfocalParams) :
    U2_P0 p / p.D - p.lam = -(Q_lam p * Q_lam p) / (4 * p.a2 * p.lam) := by
  have hD : p.D ≠ 0 := p.D_ne_zero
  have ha : p.a2 ≠ 0 := p.a2_ne_zero
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  have h4al : (4 : Q) * p.a2 * p.lam ≠ 0 := by
    intro h; rcases Q.mul_eq_zero.mp h with h1 | h2
    · rcases Q.mul_eq_zero.mp h1 with h4 | ha0
      · exact absurd h4 (by decide)
      · exact ha ha0
    · exact hl h2
  have hu := double_P0_U_sub_Dlam p
  simp only [D] at hu hD ⊢
  grind

/-- Exact factorization of `V(2 P̃₀)² = (Q_{a²} Q₁ Q_λ / 8)²`. -/
theorem V2_P0_sq_eq (p : ConfocalParams) :
    V2_P0 p * V2_P0 p = (Q_a2 p * Q_1 p * Q_lam p / 8) * (Q_a2 p * Q_1 p * Q_lam p / 8) := by
  simp only [V2_P0, U2_P0, m0_P0, Q_a2, Q_1, Q_lam, D]; grind

-- ============================================================================
-- Exact Criteria for `2 P̃₀ = T_r`, `3 P̃₀ = O`, `3 P̃₀ = T_r`, `4 P̃₀ = T_r`
-- ============================================================================

theorem smul2_P0_eq_T_a2_iff (p : ConfocalParams) :
    SplitCurve.Point.smul 2 (P0_tilde p) = T_a2 p ↔ Q_a2 p = 0 := by
  rw [SplitCurve.Point.smul_two]
  simp only [P0_tilde, T_a2]
  rw [SplitCurve.Point.double_eq_T1_iff _ p.P0_tilde_y_ne_zero]
  simp only [twistedCurve, Q_a2, D]
  have ha : p.a2 ≠ 0 := p.a2_ne_zero
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  constructor <;> intro h <;> grind

theorem smul2_P0_eq_T_1_iff (p : ConfocalParams) :
    SplitCurve.Point.smul 2 (P0_tilde p) = T_1 p ↔ Q_1 p = 0 := by
  rw [SplitCurve.Point.smul_two]
  simp only [P0_tilde, T_1]
  rw [SplitCurve.Point.double_eq_T2_iff _ p.P0_tilde_y_ne_zero]
  simp only [twistedCurve, Q_1, D]
  have ha : p.a2 ≠ 0 := p.a2_ne_zero
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  constructor <;> intro h <;> grind

theorem smul2_P0_eq_T_lam_iff (p : ConfocalParams) :
    SplitCurve.Point.smul 2 (P0_tilde p) = T_lam p ↔ Q_lam p = 0 := by
  rw [SplitCurve.Point.smul_two]
  simp only [P0_tilde, T_lam]
  rw [SplitCurve.Point.double_eq_T3_iff _ p.P0_tilde_y_ne_zero]
  simp only [twistedCurve, Q_lam, D]
  have ha : p.a2 ≠ 0 := p.a2_ne_zero
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  constructor <;> intro h <;> grind

theorem smul3_P0_eq_O_iff (p : ConfocalParams) :
    SplitCurve.Point.smul 3 (P0_tilde p) = .O ↔ U2_P0 p = 0 := by
  rw [SplitCurve.Point.smul_three]
  obtain ⟨h_on, hd⟩ := double_P0_eq p
  rw [hd]
  simp only [P0_tilde, SplitCurve.Point.add]
  by_cases hu : U2_P0 p = 0
  · simp only [hu, ↓reduceDIte]
    have hv : V2_P0 p = -(p.D * p.D) := by simp only [V2_P0, hu]; grind
    have hne : V2_P0 p ≠ p.D * p.D := by
      rw [hv]; intro h
      have h2 : (2 : Q) * (p.D * p.D) = 0 := by grind
      rcases Q.mul_eq_zero.mp h2 with h0 | h0
      · exact absurd h0 (by decide)
      · exact p.P0_tilde_y_ne_zero h0
    simp [hne]
  · simp only [hu, ↓reduceDIte]
    constructor
    · intro h; cases h
    · intro h; cases h

/-- Exact algebraic criterion for `3 P̃₀ = T_r` via collinearity of `(0, D²)`, `(U₂, V₂)`, `(Dr, 0)`. -/
private theorem smul3_P0_eq_T_core (p : ConfocalParams) (r : Q)
    (h_on_r : (0 : Q) * 0 = (twistedCurve p).rhs (p.D * r))
    (hr : r ≠ 0) (hu : U2_P0 p ≠ 0)
    (hcoll : r * (V2_P0 p - p.D * p.D) = -(p.D * U2_P0 p))
    (hx : U2_P0 p = (p.D * p.D) / (r * r) + p.D * (p.a2 + 1 + p.lam - r)) :
    SplitCurve.Point.smul 3 (P0_tilde p) = .affine (p.D * r) 0 h_on_r := by
  rw [SplitCurve.Point.smul_three]
  obtain ⟨h_on2, hd⟩ := double_P0_eq p
  rw [hd]
  simp only [P0_tilde, SplitCurve.Point.add, hu, ↓reduceDIte]
  have hm : (p.D * p.D - V2_P0 p) / (0 - U2_P0 p) = -(p.D / r) := by
    have hneg : (0 : Q) - U2_P0 p ≠ 0 := by intro h; apply hu; grind
    apply Q.mul_right_cancel hneg
    rw [Q.div_mul_cancel hneg]
    apply Q.mul_right_cancel hr
    have h3 : (-(p.D / r)) * r = -(p.D) := by
      rw [Q.neg_mul, Q.div_mul_cancel hr]
    clear h_on_r h_on2 hd hx
    grind
  have hx3 : ((p.D * p.D - V2_P0 p) / (0 - U2_P0 p)) *
      ((p.D * p.D - V2_P0 p) / (0 - U2_P0 p)) +
      (twistedCurve p).rootSum - U2_P0 p - 0 = p.D * r := by
    rw [hm]; simp only [twistedCurve, SplitCurve.rootSum]
    have hr2 : r * r ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero hr)
    have hsq : (-(p.D / r)) * (-(p.D / r)) = (p.D * p.D) / (r * r) := by
      rw [Q.neg_mul_neg, Q.div_mul_div hr hr]
    rw [hsq, hx]
    clear h_on_r h_on2 hd hcoll hm hr2 hsq hx
    grind
  have hy3 : ((p.D * p.D - V2_P0 p) / (0 - U2_P0 p)) *
      (U2_P0 p - (((p.D * p.D - V2_P0 p) / (0 - U2_P0 p)) *
        ((p.D * p.D - V2_P0 p) / (0 - U2_P0 p)) +
        (twistedCurve p).rootSum - U2_P0 p - 0)) - V2_P0 p = 0 := by
    rw [hx3, hm]; grind
  exact SplitCurve.Point.affine_inj hx3 hy3

/-- Necessary condition for `3 P̃₀ = T_a2`: the quadratic `(a⁴ + 2a² - 3)λ² + 2a²(1 - a²)λ + a⁴ = 0`. -/
private theorem smul3_P0_eq_T_a2_poly (p : ConfocalParams)
    (h3 : SplitCurve.Point.smul 3 (P0_tilde p) = T_a2 p) :
    (p.a2 * p.a2 + 2 * p.a2 - 3) * p.lam * p.lam +
      2 * p.a2 * (1 - p.a2) * p.lam + p.a2 * p.a2 = 0 := by
  rw [SplitCurve.Point.smul_three] at h3
  obtain ⟨h_on2, hd⟩ := double_P0_eq p
  rw [hd] at h3
  simp only [P0_tilde, T_a2, SplitCurve.Point.T1, twistedCurve, SplitCurve.Point.add] at h3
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
    have hx3' : m * m + (p.D * p.a2 + p.D + p.D * p.lam) - U2_P0 p - 0 = p.D * p.a2 := hx3
    have hy3' : m * (U2_P0 p - p.D * p.a2) - V2_P0 p = 0 := by
      have : m * (U2_P0 p - (m * m + (p.D * p.a2 + p.D + p.D * p.lam) - U2_P0 p - 0)) - V2_P0 p = 0 := hy3
      rw [hx3'] at this; exact this
    have hm_val : m = p.lam := by
      have hD : p.D ≠ 0 := p.D_ne_zero
      have ha : p.a2 ≠ 0 := p.a2_ne_zero
      have hDa : p.D * p.a2 ≠ 0 := by
        intro h; rcases Q.mul_eq_zero.mp h with h1 | h2
        · exact hD h1
        · exact ha h2
      have h1 : m * (p.D * p.a2) = p.lam * (p.D * p.a2) := by
        have hstep : m * (p.D * p.a2) = -(p.D * p.D) := by
          clear h_on2 hd hx3 hy3 hx3' hD ha hDa
          grind
        rw [hstep]
        clear hstep h_on2 hd hx3 hy3 hx3' hy3' hm_def hneg hu hD ha hDa
        simp only [D]; grind
      exact Q.mul_right_cancel hDa h1
    rw [hm_val] at hx3'
    clear h_on2 hd hx3 hy3 hy3' hm_def hneg hu hm_val m
    simp only [U2_P0, m0_P0, D] at hx3'
    grind

/-- Exact criterion for `4 P̃₀ = T_r` (for `r = a², 1, λ`). -/
theorem smul4_P0_eq_T_a2_iff (p : ConfocalParams) (hv : V2_P0 p ≠ 0) :
    SplitCurve.Point.smul 4 (P0_tilde p) = T_a2 p ↔
      Q_a2 p ^ 4 = 16 * p.a2 * p.a2 * p.lam * p.lam * (p.a2 - 1) * (p.a2 - p.lam) := by
  rw [SplitCurve.Point.smul_four]
  obtain ⟨h_on2, hd⟩ := double_P0_eq p
  rw [hd]
  simp only [T_a2]
  rw [SplitCurve.Point.double_eq_T1_iff _ hv]
  have hu := double_P0_U_sub_Da2 p
  simp only [twistedCurve, D] at hu ⊢
  constructor <;> intro h <;> grind

theorem smul4_P0_eq_T_1_iff (p : ConfocalParams) (hv : V2_P0 p ≠ 0) :
    SplitCurve.Point.smul 4 (P0_tilde p) = T_1 p ↔
      Q_1 p ^ 4 = 16 * p.a2 * p.a2 * p.lam * p.lam * (1 - p.a2) * (1 - p.lam) := by
  rw [SplitCurve.Point.smul_four]
  obtain ⟨h_on2, hd⟩ := double_P0_eq p
  rw [hd]
  simp only [T_1]
  rw [SplitCurve.Point.double_eq_T2_iff _ hv]
  have hu := double_P0_U_sub_D p
  simp only [twistedCurve, D] at hu ⊢
  constructor <;> intro h <;> grind

theorem smul4_P0_eq_T_lam_iff (p : ConfocalParams) (hv : V2_P0 p ≠ 0) :
    SplitCurve.Point.smul 4 (P0_tilde p) = T_lam p ↔
      Q_lam p ^ 4 = 16 * p.a2 * p.a2 * p.lam * p.lam * (p.lam - p.a2) * (p.lam - 1) := by
  rw [SplitCurve.Point.smul_four]
  obtain ⟨h_on2, hd⟩ := double_P0_eq p
  rw [hd]
  simp only [T_lam]
  rw [SplitCurve.Point.double_eq_T3_iff _ hv]
  have hu := double_P0_U_sub_Dlam p
  simp only [twistedCurve, D] at hu ⊢
  constructor <;> intro h <;> grind

-- ============================================================================
-- Non-Existence of All Three `T_{a²}`-Branches (`k P̃₀ = T_{a²}`, `k = 2, 3, 4`)
-- ============================================================================

/-- `Q_{a²} > 0` on the physical domain `a² > 1`, `λ > 0`. -/
theorem Q_a2_pos (p : ConfocalParams) : (0 : Q) < Q_a2 p := by
  simp only [Q_a2]
  have ha1 : (0 : Q) < p.a2 - 1 := Q.sub_pos.mpr p.ha2
  exact Q.add_pos p.a2_pos (Q.mul_pos ha1 p.hlam_pos)

/-- Impossibility of the `2 P̃₀ = T_{a²}` branch on `0 < λ < a²`, `a² > 1`. -/
theorem no_Ta2_branch_2 (p : ConfocalParams) :
    SplitCurve.Point.smul 2 (P0_tilde p) ≠ T_a2 p := by
  rw [ne_eq, smul2_P0_eq_T_a2_iff]
  exact Q.ne_of_gt (Q_a2_pos p)

/-- Impossibility of the `3 P̃₀ = T_{a²}` branch on `0 < λ < a²`, `a² > 1`. -/
theorem no_Ta2_branch_3 (p : ConfocalParams) :
    SplitCurve.Point.smul 3 (P0_tilde p) ≠ T_a2 p := by
  intro h3
  have hpoly := smul3_P0_eq_T_a2_poly p h3
  let A := p.a2 * p.a2 + 2 * p.a2 - 3
  have hsq_id : A * ((p.a2 * p.a2 + 2 * p.a2 - 3) * p.lam * p.lam +
      2 * p.a2 * (1 - p.a2) * p.lam + p.a2 * p.a2) =
      (A * p.lam + p.a2 * (1 - p.a2)) * (A * p.lam + p.a2 * (1 - p.a2)) +
      4 * (p.a2 * p.a2) * (p.a2 - 1) := by
    simp only [A]; grind
  rw [hpoly, Q.mul_zero] at hsq_id
  have ht1 : (0 : Q) ≤ (A * p.lam + p.a2 * (1 - p.a2)) * (A * p.lam + p.a2 * (1 - p.a2)) :=
    Q.sq_nonneg _
  have ht2 : (0 : Q) < 4 * (p.a2 * p.a2) * (p.a2 - 1) :=
    Q.mul_pos (Q.mul_pos (by decide) (Q.sq_pos_of_ne_zero p.a2_ne_zero)) (Q.sub_pos.mpr p.ha2)
  have hsum_pos : (0 : Q) < (A * p.lam + p.a2 * (1 - p.a2)) * (A * p.lam + p.a2 * (1 - p.a2)) +
      4 * (p.a2 * p.a2) * (p.a2 - 1) := by
    have hle := Q.add_le_add_right ht1 (4 * (p.a2 * p.a2) * (p.a2 - 1))
    rw [Q.zero_add] at hle
    exact Q.lt_of_lt_of_le ht2 hle
  rw [← hsq_id] at hsum_pos
  exact Q.ne_of_lt hsum_pos rfl

/-- Impossibility of the `4 P̃₀ = T_{a²}` branch on `0 < λ < a²`, `a² > 1`,
via the exact sum-of-squares identity `Q_{a²}² - 2 a² λ (2 a² - 1 - λ) = a⁴ (1 - λ)² + λ² > 0`. -/
theorem no_Ta2_branch_4 (p : ConfocalParams) :
    SplitCurve.Point.smul 4 (P0_tilde p) ≠ T_a2 p := by
  intro h4
  by_cases hv : V2_P0 p = 0
  · rw [SplitCurve.Point.smul_four] at h4
    obtain ⟨h_on2, hd⟩ := double_P0_eq p
    rw [hd] at h4
    simp only [SplitCurve.Point.double, hv, ↓reduceDIte] at h4
    exact SplitCurve.Point.T1_ne_O _ h4.symm
  · rw [smul4_P0_eq_T_a2_iff p hv] at h4
    let L := Q_a2 p * Q_a2 p
    let R := 2 * p.a2 * p.lam * (2 * p.a2 - 1 - p.lam)
    have hdiff : L - R = p.a2 * p.a2 * ((1 - p.lam) * (1 - p.lam)) + p.lam * p.lam := by
      simp only [L, R, Q_a2]; grind
    have hdiff_pos : (0 : Q) < L - R := by
      rw [hdiff]
      have h1 : (0 : Q) ≤ p.a2 * p.a2 * ((1 - p.lam) * (1 - p.lam)) :=
        Q.mul_nonneg (Q.sq_nonneg p.a2) (Q.sq_nonneg (1 - p.lam))
      have h2 : (0 : Q) < p.lam * p.lam := Q.sq_pos_of_ne_zero p.lam_ne_zero
      have hle := Q.add_le_add_right h1 (p.lam * p.lam)
      rw [Q.zero_add] at hle
      exact Q.lt_of_lt_of_le h2 hle
    have hR_lt_L : R < L := Q.sub_pos.mp hdiff_pos
    have hR_pos : (0 : Q) < R := by
      have hsum : (0 : Q) < 2 * p.a2 - 1 - p.lam := by
        have h1 : (0 : Q) < p.a2 - 1 := Q.sub_pos.mpr p.ha2
        have h2 : (0 : Q) < p.a2 - p.lam := Q.sub_pos.mpr p.hlam_lt
        have heq : 2 * p.a2 - 1 - p.lam = (p.a2 - 1) + (p.a2 - p.lam) := by grind
        rw [heq]; exact Q.add_pos h1 h2
      exact Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) p.a2_pos) p.hlam_pos) hsum
    have hL_pos : (0 : Q) < L := Q.lt_trans hR_pos hR_lt_L
    have hR2_lt_L2 : R * R < L * L := by
      have h1 := Q.mul_lt_mul_of_pos_left hR_lt_L hR_pos
      have h2 := Q.mul_lt_mul_of_pos_right hR_lt_L hL_pos
      exact Q.lt_trans h1 h2
    have hAMGM : 16 * p.a2 * p.a2 * p.lam * p.lam * (p.a2 - 1) * (p.a2 - p.lam) ≤ R * R := by
      rw [← Q.sub_nonneg]
      have hfac : R * R - 16 * p.a2 * p.a2 * p.lam * p.lam * (p.a2 - 1) * (p.a2 - p.lam) =
          4 * (p.a2 * p.a2) * (p.lam * p.lam) * ((1 - p.lam) * (1 - p.lam)) := by
        simp only [R]; grind
      rw [hfac]
      exact Q.mul_nonneg
        (Q.mul_nonneg (Q.mul_nonneg (by decide) (Q.sq_nonneg p.a2)) (Q.sq_nonneg p.lam))
        (Q.sq_nonneg (1 - p.lam))
    have hL2_eq : L * L = Q_a2 p ^ 4 := by simp only [L]; grind
    have hlt := Q.lt_of_le_of_lt hAMGM hR2_lt_L2
    rw [hL2_eq, h4] at hlt
    exact Q.ne_of_lt hlt rfl

-- ============================================================================
-- Complete Genus-0 Rational Parametrizations for ALL 8 Allowed Branches
-- ============================================================================

-- ----------------------------------------------------------------------------
-- Branch 1: N = 3 [ELL]  (3 P̃₀ = T̃_λ),  t ∈ Q ∩ (1/2, 1)
--   a² = t(2 - t) / (1 - t²),  λ = t(2 - t)
-- ----------------------------------------------------------------------------

/-- Construct the `N = 3` [ELL] confocal billiard for `1/2 < t < 1`. -/
def N3_ell_params (t : Q) (ht_lo : (1 : Q) / 2 < t) (ht_hi : t < 1) : ConfocalParams where
  a2 := t * (2 - t) / (1 - t * t)
  lam := t * (2 - t)
  ha2 := by
    have ht_pos : (0 : Q) < t := Q.lt_trans (by decide) ht_lo
    have h1mt : (0 : Q) < 1 - t := Q.sub_pos.mpr ht_hi
    have h1pt : (0 : Q) < 1 + t := Q.add_pos (by decide) ht_pos
    have hden : (0 : Q) < 1 - t * t := by
      have : 1 - t * t = (1 - t) * (1 + t) := by grind
      rw [this]; exact Q.mul_pos h1mt h1pt
    have hnum : 1 - t * t < t * (2 - t) := by
      rw [← Q.sub_pos]
      have : t * (2 - t) - (1 - t * t) = 2 * t - 1 := by grind
      rw [this]
      have h2 := Q.mul_lt_mul_of_pos_left ht_lo (by decide : (0 : Q) < 2)
      have h21 : (2 : Q) * ((1 : Q) / 2) = 1 := by decide
      rw [h21] at h2
      exact Q.sub_pos.mpr h2
    have hdiv := Q.div_lt_div_of_pos_right hnum hden
    rwa [Q.div_self (Q.ne_of_gt hden)] at hdiv
  hlam_pos := by
    have ht_pos : (0 : Q) < t := Q.lt_trans (by decide) ht_lo
    have h2mt : (0 : Q) < 2 - t := Q.sub_pos.mpr (Q.lt_trans ht_hi (by decide))
    exact Q.mul_pos ht_pos h2mt
  hlam_lt := by
    have ht_pos : (0 : Q) < t := Q.lt_trans (by decide) ht_lo
    have h2mt : (0 : Q) < 2 - t := Q.sub_pos.mpr (Q.lt_trans ht_hi (by decide))
    have hlam_pos : (0 : Q) < t * (2 - t) := Q.mul_pos ht_pos h2mt
    have h1mt : (0 : Q) < 1 - t := Q.sub_pos.mpr ht_hi
    have h1pt : (0 : Q) < 1 + t := Q.add_pos (by decide) ht_pos
    have hden : (0 : Q) < 1 - t * t := by
      have : 1 - t * t = (1 - t) * (1 + t) := by grind
      rw [this]; exact Q.mul_pos h1mt h1pt
    have hden_lt1 : 1 - t * t < 1 := by
      rw [← Q.sub_pos]
      have : 1 - (1 - t * t) = t * t := by grind
      rw [this]; exact Q.sq_pos_of_ne_zero (Q.ne_of_gt ht_pos)
    have hmul := Q.mul_lt_mul_of_pos_left hden_lt1 hlam_pos
    rw [Q.mul_one] at hmul
    have hdiv := Q.div_lt_div_of_pos_right hmul hden
    rwa [Q.mul_div_cancel (Q.ne_of_gt hden)] at hdiv
  hlam_ne_one := by
    intro h
    have hsq : (1 - t) * (1 - t) = 0 := by grind
    have h1mt : 1 - t = 0 := by rcases Q.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
    exact Q.ne_of_lt ht_hi (Q.sub_eq_zero.mp h1mt).symm

/-- **Branch 1 (`N = 3` [ELL]):** For all `t ∈ Q ∩ (1/2, 1)`, `p = N3_ell_params t` is elliptic
and satisfies `3 P̃₀ = T̃_λ`. -/
theorem N3_ell_closure (t : Q) (ht_lo : (1 : Q) / 2 < t) (ht_hi : t < 1) :
    let p := N3_ell_params t ht_lo ht_hi
    p.isElliptic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = T_lam p := by
  intro p
  have ht_pos : (0 : Q) < t := Q.lt_trans (by decide) ht_lo
  have h1mt_pos : (0 : Q) < 1 - t := Q.sub_pos.mpr ht_hi
  have h1pt_pos : (0 : Q) < 1 + t := Q.add_pos (by decide) ht_pos
  have hden_ne : 1 - t * t ≠ 0 := by
    have : 1 - t * t = (1 - t) * (1 + t) := by grind
    rw [this]; exact Q.ne_of_gt (Q.mul_pos h1mt_pos h1pt_pos)
  refine ⟨?_, ?_⟩
  · simp only [isElliptic, p, N3_ell_params]
    rw [← Q.sub_pos]
    have : 1 - t * (2 - t) = (1 - t) * (1 - t) := by grind
    rw [this]; exact Q.sq_pos_of_ne_zero (Q.ne_of_gt h1mt_pos)
  · have hu : U2_P0 p ≠ 0 := by
      have hu_eq : U2_P0 p = -(2 * t * (t * (2 - t)) * (t * (2 - t))) /
          ((1 + t) * (1 + t) * (1 - t)) := by
        have h1pt_ne : 1 + t ≠ 0 := Q.ne_of_gt h1pt_pos
        have h1mt_ne : 1 - t ≠ 0 := Q.ne_of_gt h1mt_pos
        simp only [U2_P0, m0_P0, D, p, N3_ell_params]; grind
      rw [hu_eq]
      have h2mt : (0 : Q) < 2 - t := Q.sub_pos.mpr (Q.lt_trans ht_hi (by decide))
      have hnum_pos : (0 : Q) < 2 * t * (t * (2 - t)) * (t * (2 - t)) :=
        Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) ht_pos) (Q.mul_pos ht_pos h2mt))
          (Q.mul_pos ht_pos h2mt)
      have hden_pos : (0 : Q) < (1 + t) * (1 + t) * (1 - t) :=
        Q.mul_pos (Q.mul_pos h1pt_pos h1pt_pos) h1mt_pos
      have hpos : (0 : Q) < (2 * t * (t * (2 - t)) * (t * (2 - t))) /
          ((1 + t) * (1 + t) * (1 - t)) := Q.div_pos_of_pos hnum_pos hden_pos
      have hneg := Q.neg_lt_neg hpos
      rw [Q.neg_zero] at hneg
      have hneg_eq : -(2 * t * (t * (2 - t)) * (t * (2 - t))) / ((1 + t) * (1 + t) * (1 - t)) =
          -((2 * t * (t * (2 - t)) * (t * (2 - t))) / ((1 + t) * (1 + t) * (1 - t))) := by
        rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, Q.neg_mul]
      rw [hneg_eq]
      exact Q.ne_of_lt hneg
    have hcoll : p.lam * (V2_P0 p - p.D * p.D) = -(p.D * U2_P0 p) := by
      simp only [V2_P0, U2_P0, m0_P0, D, p, N3_ell_params]; grind
    have hx : U2_P0 p = (p.D * p.D) / (p.lam * p.lam) + p.D * (p.a2 + 1 + p.lam - p.lam) := by
      have hl : p.lam ≠ 0 := p.lam_ne_zero
      simp only [U2_P0, m0_P0, D, p, N3_ell_params] at hl ⊢; grind
    exact smul3_P0_eq_T_core p p.lam _ p.lam_ne_zero hu hcoll hx

-- ----------------------------------------------------------------------------
-- Branch 2: N = 4 [ELL]  (2 P̃₀ = T̃_λ),  a² ∈ Q_{>1},  λ = a² / (a² + 1)
-- ----------------------------------------------------------------------------

/-- Construct the `N = 4` [ELL] confocal billiard for `a² > 1`. -/
def N4_ell_params (a2 : Q) (ha2 : (1 : Q) < a2) : ConfocalParams where
  a2 := a2
  lam := a2 / (a2 + 1)
  ha2 := ha2
  hlam_pos := Q.div_pos_of_pos (Q.lt_trans (by decide) ha2)
    (Q.add_pos (Q.lt_trans (by decide) ha2) (by decide))
  hlam_lt := by
    have ha_pos : (0 : Q) < a2 := Q.lt_trans (by decide) ha2
    have hden : (0 : Q) < a2 + 1 := Q.add_pos ha_pos (by decide)
    have h1 : (1 : Q) < a2 + 1 := by
      have := Q.add_lt_add_right ha2 1
      exact Q.lt_trans (by decide) this
    have hmul := Q.mul_lt_mul_of_pos_left h1 ha_pos
    rw [Q.mul_one] at hmul
    have hdiv := Q.div_lt_div_of_pos_right hmul hden
    rwa [Q.mul_div_cancel (Q.ne_of_gt hden)] at hdiv
  hlam_ne_one := by
    have hden : a2 + 1 ≠ 0 := Q.ne_of_gt (Q.add_pos (Q.lt_trans (by decide) ha2) (by decide))
    intro h; grind

/-- **Branch 2 (`N = 4` [ELL]):** For all `a² > 1`, `λ = a² / (a² + 1)` is elliptic and
satisfies `2 P̃₀ = T̃_λ`. -/
theorem N4_ell_closure (a2 : Q) (ha2 : (1 : Q) < a2) :
    let p := N4_ell_params a2 ha2
    p.isElliptic ∧ SplitCurve.Point.smul 2 (P0_tilde p) = T_lam p := by
  intro p
  have ha_pos : (0 : Q) < a2 := Q.lt_trans (by decide) ha2
  have hden_pos : (0 : Q) < a2 + 1 := Q.add_pos ha_pos (by decide)
  have hden_ne : a2 + 1 ≠ 0 := Q.ne_of_gt hden_pos
  refine ⟨?_, ?_⟩
  · simp only [isElliptic, p, N4_ell_params]
    have hlt : a2 < a2 + 1 := by
      rw [← Q.sub_pos]; have : a2 + 1 - a2 = 1 := by grind
      rw [this]; decide
    have hdiv := Q.div_lt_div_of_pos_right hlt hden_pos
    rwa [Q.div_self hden_ne] at hdiv
  · rw [smul2_P0_eq_T_lam_iff]
    simp only [Q_lam, p, N4_ell_params]; grind

-- ----------------------------------------------------------------------------
-- Branch 3: N = 4 [HYP]  (2 P̃₀ = T̃₁),  a² ∈ Q_{>2},  λ = a² / (a² - 1)
-- ----------------------------------------------------------------------------

/-- Construct the `N = 4` [HYP] confocal billiard for `a² > 2`. -/
def N4_hyp_params (a2 : Q) (ha2 : (2 : Q) < a2) : ConfocalParams where
  a2 := a2
  lam := a2 / (a2 - 1)
  ha2 := Q.lt_trans (by decide) ha2
  hlam_pos := Q.div_pos_of_pos (Q.lt_trans (by decide) ha2)
    (Q.sub_pos.mpr (Q.lt_trans (by decide) ha2))
  hlam_lt := by
    have ha_pos : (0 : Q) < a2 := Q.lt_trans (by decide) ha2
    have hden : (0 : Q) < a2 - 1 := Q.sub_pos.mpr (Q.lt_trans (by decide) ha2)
    have h1 : (1 : Q) < a2 - 1 := by
      rw [← Q.sub_pos]; have : a2 - 1 - 1 = a2 - 2 := by grind
      rw [this]; exact Q.sub_pos.mpr ha2
    have hmul := Q.mul_lt_mul_of_pos_left h1 ha_pos
    rw [Q.mul_one] at hmul
    have hdiv := Q.div_lt_div_of_pos_right hmul hden
    rwa [Q.mul_div_cancel (Q.ne_of_gt hden)] at hdiv
  hlam_ne_one := by
    have hden : a2 - 1 ≠ 0 := Q.ne_of_gt (Q.sub_pos.mpr (Q.lt_trans (by decide) ha2))
    intro h; grind

/-- **Branch 3 (`N = 4` [HYP]):** For all `a² > 2`, `λ = a² / (a² - 1)` is hyperbolic and
satisfies `2 P̃₀ = T̃₁`. -/
theorem N4_hyp_closure (a2 : Q) (ha2 : (2 : Q) < a2) :
    let p := N4_hyp_params a2 ha2
    p.isHyperbolic ∧ SplitCurve.Point.smul 2 (P0_tilde p) = T_1 p := by
  intro p
  have hden_pos : (0 : Q) < a2 - 1 := Q.sub_pos.mpr (Q.lt_trans (by decide) ha2)
  have hden_ne : a2 - 1 ≠ 0 := Q.ne_of_gt hden_pos
  refine ⟨?_, ?_⟩
  · simp only [isHyperbolic, p, N4_hyp_params]
    have hlt : a2 - 1 < a2 := by
      rw [← Q.sub_pos]; have : a2 - (a2 - 1) = 1 := by grind
      rw [this]; decide
    have hdiv := Q.div_lt_div_of_pos_right hlt hden_pos
    rwa [Q.div_self hden_ne] at hdiv
  · rw [smul2_P0_eq_T_1_iff]
    simp only [Q_1, p, N4_hyp_params]; grind

-- ----------------------------------------------------------------------------
-- Branch 4: N = 6 [ELL]  (3 P̃₀ = O),  s ∈ Q_{>1},  a² = s²,  λ = s² / (s + 1)²
-- ----------------------------------------------------------------------------

/-- Construct the `N = 6` [ELL] confocal billiard for `s > 1`. -/
def N6_ell_params (s : Q) (hs : (1 : Q) < s) : ConfocalParams where
  a2 := s * s
  lam := (s * s) / ((s + 1) * (s + 1))
  ha2 := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs
    have h := Q.mul_lt_mul_of_pos_left hs hs_pos
    rw [Q.mul_one] at h; exact Q.lt_trans hs h
  hlam_pos := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs
    have hsp : (0 : Q) < s + 1 := Q.add_pos hs_pos (by decide)
    exact Q.div_pos_of_pos (Q.mul_pos hs_pos hs_pos) (Q.mul_pos hsp hsp)
  hlam_lt := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs
    have hsp : (0 : Q) < s + 1 := Q.add_pos hs_pos (by decide)
    have hsp2 : (0 : Q) < (s + 1) * (s + 1) := Q.mul_pos hsp hsp
    have h1 : (1 : Q) < (s + 1) * (s + 1) := by
      have hgt1 : (1 : Q) < s + 1 := by
        rw [← Q.sub_pos]; have : s + 1 - 1 = s := by grind
        rw [this]; exact hs_pos
      have hm := Q.mul_lt_mul_of_pos_left hgt1 hsp
      rw [Q.mul_one] at hm; exact Q.lt_trans hgt1 hm
    have hmul := Q.mul_lt_mul_of_pos_left h1 (Q.mul_pos hs_pos hs_pos)
    rw [Q.mul_one] at hmul
    have hdiv := Q.div_lt_div_of_pos_right hmul hsp2
    rwa [Q.mul_div_cancel (Q.ne_of_gt hsp2)] at hdiv
  hlam_ne_one := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs
    have hsp_ne : s + 1 ≠ 0 := Q.ne_of_gt (Q.add_pos hs_pos (by decide))
    intro h
    have h0 : 2 * s + 1 = 0 := by grind
    have hpos : (0 : Q) < 2 * s + 1 := Q.add_pos (Q.mul_pos (by decide) hs_pos) (by decide)
    exact Q.ne_of_gt hpos h0

/-- **Branch 4 (`N = 6` [ELL]):** For all `s > 1`, `a² = s²`, `λ = s² / (s + 1)²` is elliptic
and satisfies `3 P̃₀ = O`. -/
theorem N6_ell_closure (s : Q) (hs : (1 : Q) < s) :
    let p := N6_ell_params s hs
    p.isElliptic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = .O := by
  intro p
  have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs
  have hsp : (0 : Q) < s + 1 := Q.add_pos hs_pos (by decide)
  have hsp2 : (0 : Q) < (s + 1) * (s + 1) := Q.mul_pos hsp hsp
  have hsp_ne : s + 1 ≠ 0 := Q.ne_of_gt hsp
  refine ⟨?_, ?_⟩
  · simp only [isElliptic, p, N6_ell_params]
    have hlt : s * s < (s + 1) * (s + 1) := by
      rw [← Q.sub_pos]; have : (s + 1) * (s + 1) - s * s = 2 * s + 1 := by grind
      rw [this]; exact Q.add_pos (Q.mul_pos (by decide) hs_pos) (by decide)
    have hdiv := Q.div_lt_div_of_pos_right hlt hsp2
    rwa [Q.div_self (Q.ne_of_gt hsp2)] at hdiv
  · rw [smul3_P0_eq_O_iff]
    simp only [U2_P0, m0_P0, D, p, N6_ell_params]; grind

-- ----------------------------------------------------------------------------
-- Branch 5: N = 6 [HYP] (1)  (3 P̃₀ = O),  s ∈ Q_{>2},  a² = s²,  λ = s² / (s - 1)²
-- ----------------------------------------------------------------------------

/-- Construct the `N = 6` [HYP] (family 1) confocal billiard for `s > 2`. -/
def N6_hyp1_params (s : Q) (hs : (2 : Q) < s) : ConfocalParams where
  a2 := s * s
  lam := (s * s) / ((s - 1) * (s - 1))
  ha2 := by
    have hs1 : (1 : Q) < s := Q.lt_trans (by decide) hs
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs1
    have h := Q.mul_lt_mul_of_pos_left hs1 hs_pos
    rw [Q.mul_one] at h; exact Q.lt_trans hs1 h
  hlam_pos := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs
    have hsm : (0 : Q) < s - 1 := Q.sub_pos.mpr (Q.lt_trans (by decide) hs)
    exact Q.div_pos_of_pos (Q.mul_pos hs_pos hs_pos) (Q.mul_pos hsm hsm)
  hlam_lt := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs
    have hsm1 : (1 : Q) < s - 1 := by
      rw [← Q.sub_pos]; have : s - 1 - 1 = s - 2 := by grind
      rw [this]; exact Q.sub_pos.mpr hs
    have hsm : (0 : Q) < s - 1 := Q.lt_trans (by decide) hsm1
    have hsm2 : (0 : Q) < (s - 1) * (s - 1) := Q.mul_pos hsm hsm
    have h1 : (1 : Q) < (s - 1) * (s - 1) := by
      have hm := Q.mul_lt_mul_of_pos_left hsm1 hsm
      rw [Q.mul_one] at hm; exact Q.lt_trans hsm1 hm
    have hmul := Q.mul_lt_mul_of_pos_left h1 (Q.mul_pos hs_pos hs_pos)
    rw [Q.mul_one] at hmul
    have hdiv := Q.div_lt_div_of_pos_right hmul hsm2
    rwa [Q.mul_div_cancel (Q.ne_of_gt hsm2)] at hdiv
  hlam_ne_one := by
    have hsm_ne : s - 1 ≠ 0 := Q.ne_of_gt (Q.sub_pos.mpr (Q.lt_trans (by decide) hs))
    intro h
    have h0 : 2 * s - 1 = 0 := by grind
    have hpos : (0 : Q) < 2 * s - 1 := by
      have h2s : (1 : Q) < 2 * s := Q.lt_trans (by decide) (Q.mul_lt_mul_of_pos_left hs (by decide : (0 : Q) < 2))
      exact Q.sub_pos.mpr h2s
    exact Q.ne_of_gt hpos h0

/-- **Branch 5 (`N = 6` [HYP], family 1):** For all `s > 2`, `a² = s²`, `λ = s² / (s - 1)²`
is hyperbolic and satisfies `3 P̃₀ = O`. -/
theorem N6_hyp1_closure (s : Q) (hs : (2 : Q) < s) :
    let p := N6_hyp1_params s hs
    p.isHyperbolic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = .O := by
  intro p
  have hsm : (0 : Q) < s - 1 := Q.sub_pos.mpr (Q.lt_trans (by decide) hs)
  have hsm2 : (0 : Q) < (s - 1) * (s - 1) := Q.mul_pos hsm hsm
  have hsm_ne : s - 1 ≠ 0 := Q.ne_of_gt hsm
  refine ⟨?_, ?_⟩
  · simp only [isHyperbolic, p, N6_hyp1_params]
    have hlt : (s - 1) * (s - 1) < s * s := by
      rw [← Q.sub_pos]; have : s * s - (s - 1) * (s - 1) = 2 * s - 1 := by grind
      rw [this]
      have h2s : (1 : Q) < 2 * s := Q.lt_trans (by decide) (Q.mul_lt_mul_of_pos_left hs (by decide : (0 : Q) < 2))
      exact Q.sub_pos.mpr h2s
    have hdiv := Q.div_lt_div_of_pos_right hlt hsm2
    rwa [Q.div_self (Q.ne_of_gt hsm2)] at hdiv
  · rw [smul3_P0_eq_O_iff]
    simp only [U2_P0, m0_P0, D, p, N6_hyp1_params]; grind

-- ----------------------------------------------------------------------------
-- Branch 6: N = 6 [HYP] (2)  (3 P̃₀ = T̃₁),  s ∈ Q ∩ (1, 2),
--   a² = s² / (s² - 1),  λ = s² / (2s - 1)   (Φ-dual of N = 3 [ELL])
-- ----------------------------------------------------------------------------

/-- Construct the `N = 6` [HYP] (family 2) confocal billiard for `1 < s < 2`. -/
def N6_hyp2_params (s : Q) (hs_lo : (1 : Q) < s) (hs_hi : s < 2) : ConfocalParams where
  a2 := (s * s) / (s * s - 1)
  lam := (s * s) / (2 * s - 1)
  ha2 := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs_lo
    have hden : (0 : Q) < s * s - 1 := by
      have : s * s - 1 = (s - 1) * (s + 1) := by grind
      rw [this]; exact Q.mul_pos (Q.sub_pos.mpr hs_lo) (Q.add_pos hs_pos (by decide))
    have hlt : s * s - 1 < s * s := by
      rw [← Q.sub_pos]; have : s * s - (s * s - 1) = 1 := by grind
      rw [this]; decide
    have hdiv := Q.div_lt_div_of_pos_right hlt hden
    rwa [Q.div_self (Q.ne_of_gt hden)] at hdiv
  hlam_pos := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs_lo
    have h2s : (0 : Q) < 2 * s - 1 := by
      have h1 : (1 : Q) < 2 * s := Q.lt_trans (by decide)
        (Q.mul_lt_mul_of_pos_left hs_lo (by decide : (0 : Q) < 2))
      exact Q.sub_pos.mpr h1
    exact Q.div_pos_of_pos (Q.mul_pos hs_pos hs_pos) h2s
  hlam_lt := by
    have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs_lo
    have hden1 : (0 : Q) < s * s - 1 := by
      have : s * s - 1 = (s - 1) * (s + 1) := by grind
      rw [this]; exact Q.mul_pos (Q.sub_pos.mpr hs_lo) (Q.add_pos hs_pos (by decide))
    have hden2 : (0 : Q) < 2 * s - 1 := by
      have h1 : (1 : Q) < 2 * s := Q.lt_trans (by decide)
        (Q.mul_lt_mul_of_pos_left hs_lo (by decide : (0 : Q) < 2))
      exact Q.sub_pos.mpr h1
    have hcmp : s * s - 1 < 2 * s - 1 := by
      rw [← Q.sub_pos]
      have : (2 * s - 1) - (s * s - 1) = s * (2 - s) := by grind
      rw [this]; exact Q.mul_pos hs_pos (Q.sub_pos.mpr hs_hi)
    have hmul := Q.mul_lt_mul_of_pos_left hcmp (Q.mul_pos hs_pos hs_pos)
    have hdiv := Q.div_lt_div_of_pos_right hmul (Q.mul_pos hden1 hden2)
    have hne1 : s * s - 1 ≠ 0 := Q.ne_of_gt hden1
    have hne2 : 2 * s - 1 ≠ 0 := Q.ne_of_gt hden2
    have hlhs : s * s * (s * s - 1) / ((s * s - 1) * (2 * s - 1)) = s * s / (2 * s - 1) := by grind
    have hrhs : s * s * (2 * s - 1) / ((s * s - 1) * (2 * s - 1)) = s * s / (s * s - 1) := by grind
    rwa [hlhs, hrhs] at hdiv
  hlam_ne_one := by
    have hden2 : 2 * s - 1 ≠ 0 := by
      have h1 : (1 : Q) < 2 * s := Q.lt_trans (by decide)
        (Q.mul_lt_mul_of_pos_left hs_lo (by decide : (0 : Q) < 2))
      exact Q.ne_of_gt (Q.sub_pos.mpr h1)
    intro h
    have hsq : (s - 1) * (s - 1) = 0 := by grind
    have hs1 : s - 1 = 0 := by rcases Q.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
    exact Q.ne_of_gt hs_lo (Q.sub_eq_zero.mp hs1)

/-- **Branch 6 (`N = 6` [HYP], family 2):** For all `s ∈ Q ∩ (1, 2)`,
`a² = s² / (s² - 1)`, `λ = s² / (2s - 1)` is hyperbolic and satisfies `3 P̃₀ = T̃₁`. -/
theorem N6_hyp2_closure (s : Q) (hs_lo : (1 : Q) < s) (hs_hi : s < 2) :
    let p := N6_hyp2_params s hs_lo hs_hi
    p.isHyperbolic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = T_1 p := by
  intro p
  have hs_pos : (0 : Q) < s := Q.lt_trans (by decide) hs_lo
  have hden1_pos : (0 : Q) < s * s - 1 := by
    have : s * s - 1 = (s - 1) * (s + 1) := by grind
    rw [this]; exact Q.mul_pos (Q.sub_pos.mpr hs_lo) (Q.add_pos hs_pos (by decide))
  have hden2_pos : (0 : Q) < 2 * s - 1 := by
    have h1 : (1 : Q) < 2 * s := Q.lt_trans (by decide)
      (Q.mul_lt_mul_of_pos_left hs_lo (by decide : (0 : Q) < 2))
    exact Q.sub_pos.mpr h1
  have hden1_ne : s * s - 1 ≠ 0 := Q.ne_of_gt hden1_pos
  have hden2_ne : 2 * s - 1 ≠ 0 := Q.ne_of_gt hden2_pos
  refine ⟨?_, ?_⟩
  · simp only [isHyperbolic, p, N6_hyp2_params]
    have hlt : 2 * s - 1 < s * s := by
      rw [← Q.sub_pos]; have : s * s - (2 * s - 1) = (s - 1) * (s - 1) := by grind
      rw [this]; exact Q.sq_pos_of_ne_zero (Q.ne_of_gt (Q.sub_pos.mpr hs_lo))
    have hdiv := Q.div_lt_div_of_pos_right hlt hden2_pos
    rwa [Q.div_self hden2_ne] at hdiv
  · have hu : U2_P0 p ≠ 0 := by
      have hsp : (0 : Q) < s + 1 := Q.add_pos hs_pos (by decide)
      have hsm : (0 : Q) < s - 1 := Q.sub_pos.mpr hs_lo
      have hu_eq : U2_P0 p = -(2 * s * s * s * s * s * s) /
          ((s + 1) * (s + 1) * (s - 1) * (2 * s - 1) * (2 * s - 1)) := by
        have hsp_ne : s + 1 ≠ 0 := Q.ne_of_gt hsp
        have hsm_ne : s - 1 ≠ 0 := Q.ne_of_gt hsm
        simp only [U2_P0, m0_P0, D, p, N6_hyp2_params]; grind
      rw [hu_eq]
      have hnum_pos : (0 : Q) < 2 * s * s * s * s * s * s :=
        Q.mul_pos (Q.mul_pos (Q.mul_pos (Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) hs_pos) hs_pos) hs_pos) hs_pos) hs_pos) hs_pos
      have hden_pos : (0 : Q) < (s + 1) * (s + 1) * (s - 1) * (2 * s - 1) * (2 * s - 1) :=
        Q.mul_pos (Q.mul_pos (Q.mul_pos (Q.mul_pos hsp hsp) hsm) hden2_pos) hden2_pos
      have hpos := Q.div_pos_of_pos hnum_pos hden_pos
      have hneg := Q.neg_lt_neg hpos
      rw [Q.neg_zero] at hneg
      have hneg_eq : -(2 * s * s * s * s * s * s) /
          ((s + 1) * (s + 1) * (s - 1) * (2 * s - 1) * (2 * s - 1)) =
          -((2 * s * s * s * s * s * s) /
          ((s + 1) * (s + 1) * (s - 1) * (2 * s - 1) * (2 * s - 1))) := by
        rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, Q.neg_mul]
      rw [hneg_eq]
      exact Q.ne_of_lt hneg
    have hcoll : (1 : Q) * (V2_P0 p - p.D * p.D) = -(p.D * U2_P0 p) := by
      simp only [V2_P0, U2_P0, m0_P0, D, p, N6_hyp2_params]; grind
    have hx : U2_P0 p = (p.D * p.D) / ((1 : Q) * 1) + p.D * (p.a2 + 1 + p.lam - 1) := by
      simp only [U2_P0, m0_P0, D, p, N6_hyp2_params]; grind
    have h3 := smul3_P0_eq_T_core p 1 (by rw [Q.mul_one]; exact (twistedCurve p).rhs_e2.symm ▸ rfl)
      (by decide) hu hcoll hx
    rw [h3]
    simp only [T_1, SplitCurve.Point.T2, twistedCurve]
    exact SplitCurve.Point.affine_inj (Q.mul_one _) rfl

-- ----------------------------------------------------------------------------
-- Branches 7 & 8: N = 8 [ELL] (4 P̃₀ = T̃_λ) and N = 8 [HYP] (4 P̃₀ = T̃₁)
--   Exact genus-0 parametrization via k ∈ Q with t(k) = (k² - 1)/(2(k - 3)) > 0
--   and t² - 6t + 1 > 0.
-- ----------------------------------------------------------------------------

/-- Auxiliary genus-0 parameter `t(k) = (k² - 1) / (2(k - 3))` for `N = 8`. -/
def N8_t (k : Q) : Q := (k * k - 1) / (2 * (k - 3))

/-- Auxiliary positive square root `u(k) = |t(k) - k|` satisfying `u² = t² - 6t + 1`. -/
def N8_u (k : Q) : Q :=
  let t := N8_t k
  if k ≤ t then t - k else k - t

/-- Sum `S(k) = (t² - 1)² / (4t) - (t² + 1)` of the roots `x, y`. -/
def N8_S (k : Q) : Q :=
  let t := N8_t k
  ((t * t - 1) * (t * t - 1)) / (4 * t) - (t * t + 1)

/-- Half-difference `δ(k) = (t - 1)² (t + 1) u / (4t)` of the roots `x, y`. -/
def N8_delta (k : Q) : Q :=
  let t := N8_t k
  let u := N8_u k
  ((t - 1) * (t - 1) * (t + 1) * u) / (4 * t)

/-- Larger root `x(k) = (S + δ) / 2`. -/
def N8_x (k : Q) : Q := (N8_S k + N8_delta k) / 2

/-- Smaller root `y(k) = (S - δ) / 2`. -/
def N8_y (k : Q) : Q := (N8_S k - N8_delta k) / 2

private theorem N8_identities (k : Q) (hk : k ≠ 3)
    (ht_pos : (0 : Q) < N8_t k)
    (hdisc : (0 : Q) < N8_t k * N8_t k - 6 * N8_t k + 1) :
    let t := N8_t k
    let x := N8_x k
    let y := N8_y k
    0 < y ∧ y < x ∧ x * y = t * t ∧
    (x * y - 1) * (x * y - 1) = 4 * (x + 1) * (y + 1) * t := by
  intro t x y
  have hk3 : k - 3 ≠ 0 := by intro h; exact hk (Q.sub_eq_zero.mp h)
  have ht_ne : t ≠ 0 := Q.ne_of_gt ht_pos
  have hu_sq : N8_u k * N8_u k = t * t - 6 * t + 1 := by
    simp only [N8_u, t, N8_t]
    split <;> grind
  have hu_pos : (0 : Q) < N8_u k := by
    have hu_ne : N8_u k ≠ 0 := by
      intro h0; rw [h0, Q.zero_mul] at hu_sq
      exact Q.ne_of_lt hdisc hu_sq
    simp only [N8_u] at hu_ne ⊢
    by_cases hle : k ≤ N8_t k
    · simp only [hle, ↓reduceIte] at hu_ne ⊢
      have hnn : (0 : Q) ≤ N8_t k - k := Q.sub_nonneg.mpr hle
      rw [Q.nonneg_iff] at hnn; rw [Q.pos_iff]
      have hne0 : (N8_t k - k).num ≠ 0 := Q.ne_zero_iff.mp hu_ne
      omega
    · simp only [hle, ↓reduceIte] at hu_ne ⊢
      rw [Q.le_def] at hle
      have hlt : N8_t k < k := by rw [Q.lt_def]; omega
      exact Q.sub_pos.mpr hlt
  have ht_ne_one : t ≠ 1 := by
    intro h1
    have h1' : N8_t k = 1 := h1
    rw [h1'] at hdisc
    exact absurd hdisc (by decide)
  have hd_pos : (0 : Q) < N8_delta k := by
    simp only [N8_delta]
    have htm1 : (0 : Q) < (t - 1) * (t - 1) :=
      Q.sq_pos_of_ne_zero (fun h => ht_ne_one (Q.sub_eq_zero.mp h))
    have htp1 : (0 : Q) < t + 1 := Q.add_pos ht_pos (by decide)
    exact Q.div_pos_of_pos (Q.mul_pos (Q.mul_pos htm1 htp1) hu_pos)
      (Q.mul_pos (by decide) ht_pos)
  have hS_pos : (0 : Q) < N8_S k := by
    have hS2t : N8_S k - 2 * t = ((t + 1) * (t + 1) * (t * t - 6 * t + 1)) / (4 * t) := by
      simp only [N8_S]; grind
    have htp1 : (0 : Q) < t + 1 := Q.add_pos ht_pos (by decide)
    have hgt : 2 * t < N8_S k := by
      rw [← Q.sub_pos, hS2t]
      exact Q.div_pos_of_pos (Q.mul_pos (Q.mul_pos htp1 htp1) hdisc)
        (Q.mul_pos (by decide) ht_pos)
    exact Q.lt_trans (Q.mul_pos (by decide) ht_pos) hgt
  have hd_sq : N8_delta k * N8_delta k = N8_S k * N8_S k - 4 * t * t := by
    simp only [N8_delta, N8_S]
    have h4t : (4 : Q) * t ≠ 0 := Q.ne_of_gt (Q.mul_pos (by decide) ht_pos)
    grind
  have hxy : x * y = t * t := by
    simp only [x, y, N8_x, N8_y]; grind
  have hyltx : y < x := by
    rw [← Q.sub_pos]
    have : x - y = N8_delta k := by simp only [x, y, N8_x, N8_y]; grind
    rw [this]; exact hd_pos
  have hy_pos : (0 : Q) < y := by
    by_cases hy0 : (0 : Q) < y
    · exact hy0
    · exfalso
      have hyle : y ≤ 0 := by
        rw [Q.lt_def] at hy0; rw [Q.le_def]; omega
      by_cases hx0 : x ≤ 0
      · have hsum : x + y ≤ 0 := by
          have := Q.add_le_add_right hx0 y
          rw [Q.zero_add] at this; exact Q.le_trans this hyle
        have hxy_sum : x + y = N8_S k := by simp only [x, y, N8_x, N8_y]; grind
        rw [hxy_sum] at hsum
        exact Q.ne_of_lt (Q.lt_of_lt_of_le hS_pos hsum) rfl
      · have hxpos : (0 : Q) < x := by
          rw [Q.le_def] at hx0; rw [Q.lt_def]; omega
        have hneg_y : (0 : Q) ≤ -y := by
          have := Q.neg_le_neg hyle; rwa [Q.neg_zero] at this
        have hprod_le : x * y ≤ 0 := by
          have hnn := Q.mul_nonneg (Q.le_of_lt hxpos) hneg_y
          rw [Q.mul_neg] at hnn
          have := Q.neg_le_neg hnn
          rwa [Q.neg_neg, Q.neg_zero] at this
        rw [hxy] at hprod_le
        exact Q.ne_of_lt (Q.lt_of_lt_of_le (Q.sq_pos_of_ne_zero ht_ne) hprod_le) rfl
  have hmain : (x * y - 1) * (x * y - 1) = 4 * (x + 1) * (y + 1) * t := by
    have hsum : x + y = N8_S k := by simp only [x, y, N8_x, N8_y]; grind
    simp only [N8_S] at hsum
    have h4t : (4 : Q) * t ≠ 0 := Q.ne_of_gt (Q.mul_pos (by decide) ht_pos)
    clear hu_sq hu_pos ht_ne_one hd_pos hS_pos hd_sq hyltx hy_pos hk hk3 ht_pos hdisc
    grind
  exact ⟨hy_pos, hyltx, hxy, hmain⟩

/-- Construct the `N = 8` [HYP] confocal billiard for valid `k : Q`. -/
def N8_hyp_params (k : Q) (hk : k ≠ 3)
    (ht_pos : (0 : Q) < N8_t k)
    (hdisc : (0 : Q) < N8_t k * N8_t k - 6 * N8_t k + 1) : ConfocalParams where
  a2 := N8_x k + 1
  lam := N8_y k + 1
  ha2 := by
    obtain ⟨hy, hyltx, _, _⟩ := N8_identities k hk ht_pos hdisc
    have hx := Q.lt_trans hy hyltx
    have := Q.add_lt_add_right hx 1
    rwa [Q.zero_add] at this
  hlam_pos := by
    obtain ⟨hy, _, _, _⟩ := N8_identities k hk ht_pos hdisc
    exact Q.add_pos hy (by decide)
  hlam_lt := by
    obtain ⟨_, hyltx, _, _⟩ := N8_identities k hk ht_pos hdisc
    exact Q.add_lt_add_right hyltx 1
  hlam_ne_one := by
    obtain ⟨hy, _, _, _⟩ := N8_identities k hk ht_pos hdisc
    intro h
    have hy0 : N8_y k = 0 := by grind
    exact Q.ne_of_gt hy hy0

/-- Construct the `N = 8` [ELL] confocal billiard as the `Φ`-dual of `N8_hyp_params`. -/
def N8_ell_params (k : Q) (hk : k ≠ 3)
    (ht_pos : (0 : Q) < N8_t k)
    (hdisc : (0 : Q) < N8_t k * N8_t k - 6 * N8_t k + 1) : ConfocalParams :=
  confocalDual (N8_hyp_params k hk ht_pos hdisc)

/-- **Branch 8 (`N = 8` [HYP]):** For all valid `k : Q`, `p = N8_hyp_params k` is hyperbolic
and satisfies `4 P̃₀ = T̃₁`. -/
theorem N8_hyp_closure (k : Q) (hk : k ≠ 3)
    (ht_pos : (0 : Q) < N8_t k)
    (hdisc : (0 : Q) < N8_t k * N8_t k - 6 * N8_t k + 1) :
    let p := N8_hyp_params k hk ht_pos hdisc
    p.isHyperbolic ∧ SplitCurve.Point.smul 4 (P0_tilde p) = T_1 p := by
  intro p
  obtain ⟨hy, hyltx, hxy, hmain⟩ := N8_identities k hk ht_pos hdisc
  have hx : (0 : Q) < N8_x k := Q.lt_trans hy hyltx
  refine ⟨?_, ?_⟩
  · simp only [isHyperbolic, p, N8_hyp_params]
    have := Q.add_lt_add_right hy 1
    rwa [Q.zero_add] at this
  · have hQ1_ne : Q_1 p ≠ 0 := by
      have hsq : Q_1 p * Q_1 p = 4 * (N8_x k + 1) * (N8_y k + 1) * N8_t k := by
        have hq : Q_1 p = N8_x k * N8_y k - 1 := by simp only [Q_1, p, N8_hyp_params]; grind
        rw [hq]; exact hmain
      intro h0; rw [h0, Q.zero_mul] at hsq
      have hpos : (0 : Q) < 4 * (N8_x k + 1) * (N8_y k + 1) * N8_t k :=
        Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) (Q.add_pos hx (by decide)))
          (Q.add_pos hy (by decide))) ht_pos
      exact Q.ne_of_lt hpos hsq
    have hQlam_ne : Q_lam p ≠ 0 := by
      have hq : Q_lam p = -(N8_x k * N8_y k + 2 * N8_y k + 1) := by
        simp only [Q_lam, p, N8_hyp_params]; grind
      rw [hq]
      have hpos : (0 : Q) < N8_x k * N8_y k + 2 * N8_y k + 1 :=
        Q.add_pos (Q.add_pos (Q.mul_pos hx hy) (Q.mul_pos (by decide) hy)) (by decide)
      have hneg := Q.neg_lt_neg hpos
      rw [Q.neg_zero] at hneg
      exact Q.ne_of_lt hneg
    have hQa2_ne : Q_a2 p ≠ 0 := Q.ne_of_gt (Q_a2_pos p)
    have hv : V2_P0 p ≠ 0 := by
      intro hv0
      have hsq := V2_P0_sq_eq p
      rw [hv0, Q.zero_mul] at hsq
      have h8 : (8 : Q) ≠ 0 := by decide
      have hprod : Q_a2 p * Q_1 p * Q_lam p = 0 := by
        rcases Q.mul_eq_zero.mp hsq.symm with h1 | h1 <;> grind
      rcases Q.mul_eq_zero.mp hprod with h1 | h2
      · rcases Q.mul_eq_zero.mp h1 with ha | h1'
        · exact hQa2_ne ha
        · exact hQ1_ne h1'
      · exact hQlam_ne h2
    rw [smul4_P0_eq_T_1_iff p hv]
    have hq : Q_1 p = N8_x k * N8_y k - 1 := by simp only [Q_1, p, N8_hyp_params]; grind
    rw [hq]
    simp only [p, N8_hyp_params]
    grind

/-- **Branch 7 (`N = 8` [ELL]):** For all valid `k : Q`, `p = N8_ell_params k` is elliptic
and satisfies `4 P̃₀ = T̃_λ`. -/
theorem N8_ell_closure (k : Q) (hk : k ≠ 3)
    (ht_pos : (0 : Q) < N8_t k)
    (hdisc : (0 : Q) < N8_t k * N8_t k - 6 * N8_t k + 1) :
    let p := N8_ell_params k hk ht_pos hdisc
    p.isElliptic ∧ SplitCurve.Point.smul 4 (P0_tilde p) = T_lam p := by
  intro p
  obtain ⟨hy, hyltx, hxy, hmain⟩ := N8_identities k hk ht_pos hdisc
  have hx : (0 : Q) < N8_x k := Q.lt_trans hy hyltx
  have hyp1_pos : (0 : Q) < N8_y k + 1 := Q.add_pos hy (by decide)
  have hyp1_ne : N8_y k + 1 ≠ 0 := Q.ne_of_gt hyp1_pos
  refine ⟨?_, ?_⟩
  · simp only [p, N8_ell_params]
    rw [confocalDual_hyperbolic_iff]
    exact (N8_hyp_closure k hk ht_pos hdisc).1
  · have hQlam_eq : Q_lam p = (N8_x k * N8_y k - 1) / ((N8_y k + 1) * (N8_y k + 1)) := by
      simp only [Q_lam, p, N8_ell_params, confocalDual, N8_hyp_params]; grind
    have hQlam_ne : Q_lam p ≠ 0 := by
      rw [hQlam_eq]
      intro h0
      have hnum : N8_x k * N8_y k - 1 = 0 := by grind
      rw [hnum, Q.zero_mul] at hmain
      have hpos : (0 : Q) < 4 * (N8_x k + 1) * (N8_y k + 1) * N8_t k :=
        Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) (Q.add_pos hx (by decide))) hyp1_pos) ht_pos
      exact Q.ne_of_lt hpos hmain
    have hQ1_ne : Q_1 p ≠ 0 := by
      have hq : Q_1 p = -(N8_x k * N8_y k + 2 * N8_y k + 1) / ((N8_y k + 1) * (N8_y k + 1)) := by
        simp only [Q_1, p, N8_ell_params, confocalDual, N8_hyp_params]
        clear hmain hxy hx hy hyltx hQlam_eq hQlam_ne
        have h1 : (1 / (N8_y k + 1)) * (N8_y k + 1) = 1 := Q.div_mul_cancel hyp1_ne
        have h2 : ((N8_x k + 1) / (N8_y k + 1)) * (N8_y k + 1) = N8_x k + 1 := Q.div_mul_cancel hyp1_ne
        have hsq_ne : (N8_y k + 1) * (N8_y k + 1) ≠ 0 := Q.ne_of_gt (Q.mul_pos hyp1_pos hyp1_pos)
        apply Q.mul_right_cancel hsq_ne
        rw [Q.div_mul_cancel hsq_ne]
        grind
      rw [hq]
      intro h0
      have hnum : N8_x k * N8_y k + 2 * N8_y k + 1 = 0 := by grind
      have hpos : (0 : Q) < N8_x k * N8_y k + 2 * N8_y k + 1 :=
        Q.add_pos (Q.add_pos (Q.mul_pos hx hy) (Q.mul_pos (by decide) hy)) (by decide)
      exact Q.ne_of_gt hpos hnum
    have hQa2_ne : Q_a2 p ≠ 0 := Q.ne_of_gt (Q_a2_pos p)
    have hv : V2_P0 p ≠ 0 := by
      intro hv0
      have hsq := V2_P0_sq_eq p
      rw [hv0, Q.zero_mul] at hsq
      have hprod : Q_a2 p * Q_1 p * Q_lam p = 0 := by
        rcases Q.mul_eq_zero.mp hsq.symm with h1 | h1 <;> grind
      rcases Q.mul_eq_zero.mp hprod with h1 | h2
      · rcases Q.mul_eq_zero.mp h1 with ha | h1'
        · exact hQa2_ne ha
        · exact hQ1_ne h1'
      · exact hQlam_ne h2
    rw [smul4_P0_eq_T_lam_iff p hv, hQlam_eq]
    simp only [p, N8_ell_params, confocalDual, N8_hyp_params]
    -- Clear denominator `(y + 1)^8`
    have hy8 : (N8_y k + 1) ^ 8 ≠ 0 := by
      have h2 := Q.ne_of_gt (Q.mul_pos hyp1_pos hyp1_pos)
      have h4 := Q.ne_of_gt (Q.sq_pos_of_ne_zero h2)
      have h8 := Q.ne_of_gt (Q.sq_pos_of_ne_zero h4)
      have heq : (N8_y k + 1) ^ 8 =
          ((N8_y k + 1) * (N8_y k + 1)) * ((N8_y k + 1) * (N8_y k + 1)) *
          (((N8_y k + 1) * (N8_y k + 1)) * ((N8_y k + 1) * (N8_y k + 1))) := by grind
      rw [heq]; exact h8
    apply Q.mul_right_cancel hy8
    have hlhs : ((N8_x k * N8_y k - 1) / ((N8_y k + 1) * (N8_y k + 1))) ^ 4 * (N8_y k + 1) ^ 8 =
        (N8_x k * N8_y k - 1) ^ 4 := by
      clear hmain hxy hx hy hyltx hQlam_eq hQlam_ne hQ1_ne hQa2_ne hv
      have hdiv : ((N8_x k * N8_y k - 1) / ((N8_y k + 1) * (N8_y k + 1))) *
          ((N8_y k + 1) * (N8_y k + 1)) = N8_x k * N8_y k - 1 :=
        Q.div_mul_cancel (Q.ne_of_gt (Q.mul_pos hyp1_pos hyp1_pos))
      grind
    have hrhs : 16 * ((N8_x k + 1) / (N8_y k + 1)) * ((N8_x k + 1) / (N8_y k + 1)) *
        (1 / (N8_y k + 1)) * (1 / (N8_y k + 1)) *
        (1 / (N8_y k + 1) - (N8_x k + 1) / (N8_y k + 1)) * (1 / (N8_y k + 1) - 1) *
        (N8_y k + 1) ^ 8 =
        16 * (N8_x k + 1) * (N8_x k + 1) * (N8_y k + 1) * (N8_y k + 1) * (N8_x k * N8_y k) := by
      clear hmain hxy hx hy hyltx hQlam_eq hQlam_ne hQ1_ne hQa2_ne hv hlhs
      have h1 : (1 / (N8_y k + 1)) * (N8_y k + 1) = 1 := Q.div_mul_cancel hyp1_ne
      have h2 : ((N8_x k + 1) / (N8_y k + 1)) * (N8_y k + 1) = N8_x k + 1 := Q.div_mul_cancel hyp1_ne
      grind
    rw [hlhs, hrhs]
    clear hlhs hrhs hy8 hyp1_pos hyp1_ne hQlam_eq hQlam_ne hQ1_ne hQa2_ne hv hx hy hyltx
    grind

-- ============================================================================
-- Mandatory Non-Vacuity Kernel-Checked `example` Witnesses for ALL 8 Branches
-- ============================================================================

/-- Witness 1 (`N = 3` [ELL]): `t = 2/3` yields `(a², λ) = (8/5, 8/9)`. -/
example :
    let p := N3_ell_params ((2 : Q) / 3) (by decide) (by decide)
    p.a2 = (8 : Q) / 5 ∧ p.lam = (8 : Q) / 9 ∧
    p.isElliptic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = T_lam p := by
  refine ⟨by decide, by decide, ?_⟩
  exact N3_ell_closure ((2 : Q) / 3) (by decide) (by decide)

/-- Witness 2 (`N = 4` [ELL]): `a² = 2` yields `(a², λ) = (2, 2/3)`. -/
example :
    let p := N4_ell_params 2 (by decide)
    p.a2 = 2 ∧ p.lam = (2 : Q) / 3 ∧
    p.isElliptic ∧ SplitCurve.Point.smul 2 (P0_tilde p) = T_lam p := by
  refine ⟨by decide, by decide, ?_⟩
  exact N4_ell_closure 2 (by decide)

/-- Witness 3 (`N = 4` [HYP]): `a² = 5/2` yields `(a², λ) = (5/2, 5/3)`. -/
example :
    let p := N4_hyp_params ((5 : Q) / 2) (by decide)
    p.a2 = (5 : Q) / 2 ∧ p.lam = (5 : Q) / 3 ∧
    p.isHyperbolic ∧ SplitCurve.Point.smul 2 (P0_tilde p) = T_1 p := by
  refine ⟨by decide, by decide, ?_⟩
  exact N4_hyp_closure ((5 : Q) / 2) (by decide)

/-- Witness 4 (`N = 6` [ELL]): `s = 2` yields `(a², λ) = (4, 4/9)`. -/
example :
    let p := N6_ell_params 2 (by decide)
    p.a2 = 4 ∧ p.lam = (4 : Q) / 9 ∧
    p.isElliptic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = .O := by
  refine ⟨by decide, by decide, ?_⟩
  exact N6_ell_closure 2 (by decide)

/-- Witness 5 (`N = 6` [HYP], family 1): `s = 3` yields `(a², λ) = (9, 9/4)`. -/
example :
    let p := N6_hyp1_params 3 (by decide)
    p.a2 = 9 ∧ p.lam = (9 : Q) / 4 ∧
    p.isHyperbolic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = .O := by
  refine ⟨by decide, by decide, ?_⟩
  exact N6_hyp1_closure 3 (by decide)

/-- Witness 6 (`N = 6` [HYP], family 2): `s = 3/2` yields `(a², λ) = (9/5, 9/8)`. -/
example :
    let p := N6_hyp2_params ((3 : Q) / 2) (by decide) (by decide)
    p.a2 = (9 : Q) / 5 ∧ p.lam = (9 : Q) / 8 ∧
    p.isHyperbolic ∧ SplitCurve.Point.smul 3 (P0_tilde p) = T_1 p := by
  refine ⟨by decide, by decide, ?_⟩
  exact N6_hyp2_closure ((3 : Q) / 2) (by decide) (by decide)

/-- Witness 7 (`N = 8` [ELL]): `k = 5` yields `(a², λ) = (8/3, 8/35)`. -/
example :
    let p := N8_ell_params 5 (by decide) (by decide) (by decide)
    p.a2 = (8 : Q) / 3 ∧ p.lam = (8 : Q) / 35 ∧
    p.isElliptic ∧ SplitCurve.Point.smul 4 (P0_tilde p) = T_lam p := by
  refine ⟨by decide, by decide, ?_⟩
  exact N8_ell_closure 5 (by decide) (by decide) (by decide)

/-- Witness 8 (`N = 8` [HYP]): `k = 5` yields `(a², λ) = (35/3, 35/8)`. -/
example :
    let p := N8_hyp_params 5 (by decide) (by decide) (by decide)
    p.a2 = (35 : Q) / 3 ∧ p.lam = (35 : Q) / 8 ∧
    p.isHyperbolic ∧ SplitCurve.Point.smul 4 (P0_tilde p) = T_1 p := by
  refine ⟨by decide, by decide, ?_⟩
  exact N8_hyp_closure 5 (by decide) (by decide) (by decide)

end Billiards.PonceletArithmetic
