/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.PonceletArithmetic.CongruentNumber

/-!
# Theorem 2 & Theorem 5: Mazur Full-2-Torsion Collapse & Elementary `X₁(2, 10)` Reduction

Formalizes with 100% honest external-theorem isolation (NO hidden axioms — classical deep
arithmetic theorems appear strictly as explicit `Prop` hypotheses):
1. **Theorem 2 (`confocal_period_collapse`):** Conditional on `MazurFullTwoTorsionBound`
   (an elliptic curve over `Q` with full `Q`-rational 2-torsion has torsion point orders in
   `{1, 2, 3, 4, 6, 8}`), any rational confocal elliptical billiard of primitive period `N ≥ 3`
   satisfies `N ∈ {3, 4, 6, 8}` (and `N ∈ {4, 6, 8}` for hyperbolic caustics);
2. **Theorem 5 (`tate_X1_2_10_identity` & `tate_full_two_torsion_impossible`):**
   - **Unconditional** exact polynomial identity for the Tate normal form `E_b` of an elliptic
     curve with a rational 5-torsion point and one rational 2-torsion root `x₀ = -t²`
     (`b = t²(2t - 1)/(t - 1)²`):
     $$\operatorname{disc}\!\left(\frac{f_b(x)}{x + t^2}\right) (t - 1)^8 = (2t - 1)^5 (4t^2 - 2t - 1);$$
   - Conditional on `X1_2_10_rank0` (`Y² = X³ - 2X² + 1` has only `X ∈ {0, 1, 2}` over `Q`),
     no non-degenerate `t ∉ {0, 1, 1/2}` makes the residual 2-torsion quadratic split over `Q`,
     eliminating `Z/2 × Z/10` (hence periods `N ∈ {5, 10}`) independently of Mazur's full theorem.
-/

namespace Billiards.PonceletArithmetic

open Billiards.NoSlip
open ConfocalParams

-- ============================================================================
-- Theorem 2: Sharp Period Collapse via Explicit Mazur Full-2-Torsion Hypothesis
-- ============================================================================

/-- Exact order `m` of a rational point `P` on a split Weierstrass curve `C`. -/
def HasOrder {C : SplitCurve} (P : SplitCurve.Point C) (m : Nat) : Prop :=
  0 < m ∧ SplitCurve.Point.smul m P = .O ∧
    ∀ d : Nat, 0 < d → d < m → SplitCurve.Point.smul d P ≠ .O

/-- Explicit classical hypothesis (Mazur's Torsion Theorem, 1977, for full 2-torsion):
every torsion point on an elliptic curve over `Q` with full `Q`-rational 2-torsion
(`E(Q)[2] ≅ Z/2 × Z/2`) has order in `{1, 2, 3, 4, 6, 8}`. -/
def MazurFullTwoTorsionBound (C : SplitCurve) : Prop :=
  ∀ (P : SplitCurve.Point C) (m : Nat),
    HasOrder P m → (m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 8)

/-- Exact Dragović–Radnović periodicity dictionary on `twistedCurve p` for primitive period `N ≥ 3`:
- Odd `N`: elliptic caustic only, `ord(P̃₀) = 2 N`;
- Even `N ≡ 2 (mod 4)`: `ord(P̃₀) ∈ {N / 2, N}`;
- Even `N ≡ 0 (mod 4)`: `ord(P̃₀) = N`. -/
def IsPeriodicOfPeriod (p : ConfocalParams) (N : Nat) : Prop :=
  3 ≤ N ∧
  (if N % 2 = 1 then
    p.isElliptic ∧ HasOrder (P0_tilde p) (2 * N)
   else if N % 4 = 2 then
    HasOrder (P0_tilde p) (N / 2) ∨ HasOrder (P0_tilde p) N
   else
    HasOrder (P0_tilde p) N)

/-- **Theorem 2 (`confocal_period_collapse`):** Conditional on `MazurFullTwoTorsionBound`,
any rational confocal elliptical billiard of primitive period `N ≥ 3` has `N ∈ {3, 4, 6, 8}`
(and `N ∈ {4, 6, 8}` if the caustic is hyperbolic). -/
theorem confocal_period_collapse (p : ConfocalParams) (N : Nat)
    (hMazur : MazurFullTwoTorsionBound (twistedCurve p))
    (hPer : IsPeriodicOfPeriod p N) :
    (N = 3 ∨ N = 4 ∨ N = 6 ∨ N = 8) ∧ (p.isHyperbolic → N = 4 ∨ N = 6 ∨ N = 8) := by
  obtain ⟨hN3, hdict⟩ := hPer
  by_cases hodd : N % 2 = 1
  · simp only [hodd, ↓reduceIte] at hdict
    obtain ⟨hell, hord⟩ := hdict
    have hbd := hMazur (P0_tilde p) (2 * N) hord
    have hN : N = 3 := by omega
    refine ⟨Or.inl hN, ?_⟩
    intro hhyp
    exact absurd ⟨hell, hhyp⟩ (not_both_elliptic_hyperbolic p)
  · simp only [hodd, ↓reduceIte] at hdict
    by_cases hmod4 : N % 4 = 2
    · simp only [hmod4, ↓reduceIte] at hdict
      rcases hdict with hhalf | hfull
      · have hbd := hMazur (P0_tilde p) (N / 2) hhalf
        have hN : N = 6 := by omega
        exact ⟨Or.inr (Or.inr (Or.inl hN)), fun _ => Or.inr (Or.inl hN)⟩
      · have hbd := hMazur (P0_tilde p) N hfull
        have hN : N = 6 := by omega
        exact ⟨Or.inr (Or.inr (Or.inl hN)), fun _ => Or.inr (Or.inl hN)⟩
    · simp only [hmod4, ↓reduceIte] at hdict
      have hbd := hMazur (P0_tilde p) N hdict
      have hN : N = 4 ∨ N = 8 := by omega
      rcases hN with rfl | rfl
      · exact ⟨Or.inr (Or.inl rfl), fun _ => Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), fun _ => Or.inr (Or.inr rfl)⟩

/-- Concrete non-vacuity witness for `IsPeriodicOfPeriod`: `(a², λ) = (2, 2/3)` has `ord(P̃₀) = 4`,
hence `IsPeriodicOfPeriod p 4`. -/
example :
    let p := N4_ell_params 2 (by decide)
    IsPeriodicOfPeriod p 4 := by
  intro p
  refine ⟨by decide, ?_⟩
  simp only [show (4 : Nat) % 2 = 1 ↔ False by decide, ↓reduceIte,
    show (4 : Nat) % 4 = 2 ↔ False by decide]
  have h2 : SplitCurve.Point.smul 2 (P0_tilde p) = T_lam p := (N4_ell_closure 2 (by decide)).2
  have h2d : SplitCurve.Point.double (P0_tilde p) = T_lam p := by
    rwa [SplitCurve.Point.smul_two] at h2
  have h4 : SplitCurve.Point.smul 4 (P0_tilde p) = .O := by
    rw [SplitCurve.Point.smul_four, h2d]
    exact SplitCurve.Point.double_T3 _
  refine ⟨by decide, h4, ?_⟩
  intro d hd0 hd4
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · rw [SplitCurve.Point.smul_one]; intro h; cases h
  · rw [h2]; exact SplitCurve.Point.T3_ne_O _
  · -- `3 • P̃₀ = (2 • P̃₀) + P̃₀ = T_λ + P̃₀ ≠ O` since `x(T_λ) = Dλ ≠ 0 = x(P̃₀)`
    rw [SplitCurve.Point.smul_three, h2d]
    simp only [T_lam, SplitCurve.Point.T3, P0_tilde, twistedCurve, SplitCurve.Point.add]
    have hne : p.D * p.lam ≠ 0 := by
      intro h; rcases Q.mul_eq_zero.mp h with hD | hl
      · exact p.D_ne_zero hD
      · exact p.lam_ne_zero hl
    simp only [hne, ↓reduceDIte]
    intro h; cases h

-- ============================================================================
-- Theorem 5: Unconditional Tate Normal Form `X₁(2, 10)` Polynomial Identity
--            & Elementary Impossibility of `N ∈ {5, 10}`
-- ============================================================================

/-- Tate normal form parameter `b(t) = t² (2t - 1) / (t - 1)²` for an elliptic curve with a
rational 5-torsion point and one rational 2-torsion root `x₀ = -t²`. -/
def tate_b (t : Q) : Q := t * t * (2 * t - 1) / ((t - 1) * (t - 1))

/-- 2-torsion cubic `f_b(x) = 4x³ + (b² - 6b + 1)x² + 2b(b - 1)x + b²` of the Tate normal form
`E_b : y² + (1 - b)xy - by = x³ - bx²`. -/
def tate_cubic (b x : Q) : Q :=
  4 * x * x * x + (b * b - 6 * b + 1) * x * x + 2 * b * (b - 1) * x + b * b

/-- Residual quadratic linear coefficient `q₁(t)` of `f_{b(t)}(x) / (x + t²) = 4x² + q₁ x + q₀`. -/
def tate_q1 (t : Q) : Q :=
  let b := tate_b t
  (b * b - 6 * b + 1) - 4 * t * t

/-- Residual quadratic constant coefficient `q₀(t)` of `f_{b(t)}(x) / (x + t²) = 4x² + q₁ x + q₀`. -/
def tate_q0 (t : Q) : Q :=
  let b := tate_b t
  2 * b * (b - 1) - tate_q1 t * (t * t)

/-- Discriminant `q₁(t)² - 16 q₀(t)` of the residual 2-torsion quadratic `f_{b(t)}(x) / (x + t²)`. -/
def tate_residual_disc (t : Q) : Q :=
  tate_q1 t * tate_q1 t - 16 * tate_q0 t

/-- **Theorem 5 (Exact Factorization):** `x₀ = -t²` is an exact root of `f_{b(t)}(x)` and
`f_{b(t)}(x) = (x + t²)(4x² + q₁(t) x + q₀(t))` identically for all `t ≠ 1`. -/
theorem tate_cubic_factor (t x : Q) (ht : t ≠ 1) :
    tate_cubic (tate_b t) (-(t * t)) = 0 ∧
    tate_cubic (tate_b t) x = (x + t * t) * (4 * x * x + tate_q1 t * x + tate_q0 t) := by
  have ht1 : t - 1 ≠ 0 := by intro h; exact ht (Q.sub_eq_zero.mp h)
  have ht2 : (t - 1) * (t - 1) ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero ht1)
  have hb : tate_b t * ((t - 1) * (t - 1)) = t * t * (2 * t - 1) := Q.div_mul_cancel ht2
  constructor
  · simp only [tate_cubic]
    have hmul : tate_cubic (tate_b t) (-(t * t)) * ((t - 1) * (t - 1)) ^ 2 = 0 := by
      simp only [tate_cubic]; grind
    have hne : ((t - 1) * (t - 1)) ^ 2 ≠ 0 := by
      rw [Q.pow_two]; exact Q.ne_of_gt (Q.sq_pos_of_ne_zero ht2)
    rcases Q.mul_eq_zero.mp hmul with h0 | h0
    · exact h0
    · exact absurd h0 hne
  · simp only [tate_cubic, tate_q1, tate_q0]
    have hmul : (tate_cubic (tate_b t) x -
        (x + t * t) * (4 * x * x + tate_q1 t * x + tate_q0 t)) *
        ((t - 1) * (t - 1)) ^ 2 = 0 := by
      simp only [tate_cubic, tate_q1, tate_q0]; grind
    have hne : ((t - 1) * (t - 1)) ^ 2 ≠ 0 := by
      rw [Q.pow_two]; exact Q.ne_of_gt (Q.sq_pos_of_ne_zero ht2)
    rcases Q.mul_eq_zero.mp hmul with h0 | h0
    · exact Q.sub_eq_zero.mp h0
    · exact absurd h0 hne

/-- **Theorem 5 (Unconditional Exact `X₁(2, 10)` Discriminant Identity):**
For all `t : Q` with `t ≠ 1`,
$$\operatorname{disc}\!\left(\frac{f_{b(t)}(x)}{x + t^2}\right) (t - 1)^8 = (2t - 1)^5 (4t^2 - 2t - 1).$$ -/
theorem tate_X1_2_10_identity (t : Q) (ht : t ≠ 1) :
    tate_residual_disc t * (t - 1) ^ 8 = (2 * t - 1) ^ 5 * (4 * t * t - 2 * t - 1) := by
  have ht1 : t - 1 ≠ 0 := by intro h; exact ht (Q.sub_eq_zero.mp h)
  have ht2 : (t - 1) * (t - 1) ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero ht1)
  have hb : tate_b t * ((t - 1) * (t - 1)) = t * t * (2 * t - 1) := Q.div_mul_cancel ht2
  -- Express `q1 * (t - 1)^4` and `q0 * (t - 1)^4` as pure polynomials in `t`
  let D2 := (t - 1) * (t - 1)
  let N := t * t * (2 * t - 1)
  have hq1 : tate_q1 t * (D2 * D2) = N * N - 6 * N * D2 + D2 * D2 - 4 * t * t * (D2 * D2) := by
    simp only [tate_q1, D2, N]; grind
  have hq0 : tate_q0 t * (D2 * D2) =
      2 * N * (N - D2) - (N * N - 6 * N * D2 + D2 * D2 - 4 * t * t * (D2 * D2)) * (t * t) := by
    simp only [tate_q0, D2, N]
    rw [← hq1]; grind
  have h8 : (t - 1) ^ 8 = (D2 * D2) * (D2 * D2) := by simp only [D2]; grind
  rw [h8]
  have hdisc : tate_residual_disc t * ((D2 * D2) * (D2 * D2)) =
      (tate_q1 t * (D2 * D2)) * (tate_q1 t * (D2 * D2)) -
      16 * (tate_q0 t * (D2 * D2)) * (D2 * D2) := by
    simp only [tate_residual_disc]; grind
  rw [hdisc, hq1, hq0]
  clear hdisc hq1 hq0 h8 hb ht2 ht1
  simp only [D2, N]
  grind

/-- Explicit classical hypothesis (Cremona `20a2`, 2-descent): the rank-0 elliptic curve
`X₁(2, 10) : Y² = X³ - 2 X² + 1` has only the 5 rational affine points with `X ∈ {0, 1, 2}`. -/
def X1_2_10_rank0 : Prop :=
  ∀ X Y : Q, Y * Y = X * X * X - 2 * X * X + 1 → X = 0 ∨ X = 1 ∨ X = 2

/-- **Theorem 5 (Impossibility of `Z/2 × Z/10` / Periods `N ∈ {5, 10}`):**
Conditional on `X1_2_10_rank0`, for any non-cuspidal `t ∉ {0, 1, 1/2}`, the residual
2-torsion quadratic of `E_{b(t)}` cannot split over `Q` (its discriminant is never a rational
square). -/
theorem tate_full_two_torsion_impossible (hRank0 : X1_2_10_rank0)
    (t w : Q) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht_half : t ≠ (1 : Q) / 2) :
    w * w ≠ tate_residual_disc t := by
  intro hw
  have h2t1 : 2 * t - 1 ≠ 0 := by
    intro h; apply ht_half; grind
  have h2t1_sq : (2 * t - 1) * (2 * t - 1) ≠ 0 := Q.ne_of_gt (Q.sq_pos_of_ne_zero h2t1)
  have hid := tate_X1_2_10_identity t ht1
  let X := 2 * t
  let Y := w * (t - 1) ^ 4 / ((2 * t - 1) * (2 * t - 1))
  have hY_on : Y * Y = X * X * X - 2 * X * X + 1 := by
    have hmul : Y * Y * ((2 * t - 1) * (2 * t - 1)) ^ 2 =
        (X * X * X - 2 * X * X + 1) * ((2 * t - 1) * (2 * t - 1)) ^ 2 := by
      have hY_clear : Y * ((2 * t - 1) * (2 * t - 1)) = w * (t - 1) ^ 4 :=
        Q.div_mul_cancel h2t1_sq
      have hstep : Y * Y * ((2 * t - 1) * (2 * t - 1)) ^ 2 =
          (w * w) * (t - 1) ^ 8 := by
        clear hid hRank0 ht0 ht1 ht_half hw
        grind
      rw [hstep, hw, hid]
      clear hstep hY_clear hw hid hRank0 ht0 ht1 ht_half h2t1 h2t1_sq Y
      simp only [X]
      grind
    have hne : ((2 * t - 1) * (2 * t - 1)) ^ 2 ≠ 0 := by
      rw [Q.pow_two]; exact Q.ne_of_gt (Q.sq_pos_of_ne_zero h2t1_sq)
    exact Q.mul_right_cancel hne hmul
  rcases hRank0 X Y hY_on with h0 | h1 | h2
  · exact ht0 (by simp only [X] at h0; grind)
  · exact ht_half (by simp only [X] at h1; grind)
  · exact ht1 (by simp only [X] at h2; grind)

/-- Concrete non-vacuity witness for `tate_X1_2_10_identity` at `t = 2`:
`b = 12`, `q₁ = 57`, `q₀ = 36`, `disc · (t - 1)⁸ = 2673 = 3⁵ · 11 = (2t - 1)⁵ (4t² - 2t - 1)`. -/
example :
    tate_residual_disc 2 * ((2 : Q) - 1) ^ 8 = 2673 ∧
    (2 * (2 : Q) - 1) ^ 5 * (4 * 2 * 2 - 2 * 2 - 1) = 2673 := by
  decide

end Billiards.PonceletArithmetic
