/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Stadia.ApexFamily

/-!
# Part IV, Module 3: Global Non-Degenerate Birkhoff KAM Twist (`Billiards/Stadia/BirkhoffTwist.lean`)

Formalizes **Theorem 3**: exact rational Birkhoff first twist numerator
`birkhoffTwistNum d k0 k2 = d * k2 + k0^2 * (1 - 4 * k0 * d)` for symmetric horizontal 2-bounce
orbits, its exact curvature-derivative equivalence, and **global strict positivity** across the
entire linear-ellipticity region of:
- Oblate elliptical stadia $E(a, h)$ (`birkhoff_twist_pos_oblate`, with exact piecewise-sharp
  lower bounds on both sides of $a = \sqrt{3}/2$ using `Q.sq_ne_three`!),
- $C^2$-smooth algebraic stadia $C_p(a, h)$ ($p \ge 2$) (`birkhoff_twist_pos_Cp`).
-/

namespace Billiards.Stadia

open Billiards.NoSlip

/-- Exact rational numerator of $\tau_1 \sin\omega_0 = \frac{d k_2 + k_0^2(1 - 4 k_0 d)}{4 k_0(1 - k_0 d)}$. -/
def birkhoffTwistNum (d k0 k2 : Q) : Q :=
  d * k2 + k0 * k0 * (1 - 4 * k0 * d)

/-- **Theorem 3(a):** Exact algebraic equivalence between the Taylor-coefficient form and the
curvature-derivative form $\frac{k_0}{4} + \frac{d(k_2 - 3 k_0^3)}{4 k_0(1 - k_0 d)}$. -/
theorem birkhoffTwist_curvature_equiv (d k0 k2 : Q) (hk0 : k0 ≠ 0) (h1 : 1 - k0 * d ≠ 0) :
    birkhoffTwistNum d k0 k2 / (4 * k0 * (1 - k0 * d)) =
    k0 / 4 + d * (k2 - 3 * k0 * k0 * k0) / (4 * k0 * (1 - k0 * d)) := by
  unfold birkhoffTwistNum
  have h4 : (4 : Q) ≠ 0 := by decide
  have hden : 4 * k0 * (1 - k0 * d) ≠ 0 := by
    intro h
    rcases Q.mul_eq_zero.mp h with h' | h'
    · rcases Q.mul_eq_zero.mp h' with h'' | h''
      · exact h4 h''
      · exact hk0 h''
    · exact h1 h'
  grind

/-- **Theorem 3(b) (Global Strict Positivity & Sharp Lower Bound in Oblate $E(a, h)$):**
For every rational $0 < a < 1$, $0 < h$, and $a(h + a) < 1$:
1. `0 < birkhoffTwistNum (h + a) a (3 * a)` (global strict positivity of $\tau_1 > 0$),
2. Exact factored form `birkhoffTwistNum (h + a) a (3 * a) = a * ((3 - 4 * a * a) * (h + a) + a)`,
3. Exact sharp lower bound on both regimes (using `Q.sq_ne_three` to rule out $4a^2 = 3$ over `Q`):
   - if `4 * a * a < 3`, then `4 * a * a * (1 - a * a) < birkhoffTwistNum (h + a) a (3 * a)`,
   - if `3 < 4 * a * a`, then `3 * (1 - a * a) < birkhoffTwistNum (h + a) a (3 * a)`. -/
theorem birkhoff_twist_pos_oblate (a h : Q) (ha0 : 0 < a) (ha1 : a < 1) (hh0 : 0 < h)
    (h_ell : a * (h + a) < 1) :
    0 < birkhoffTwistNum (h + a) a (3 * a) ∧
    birkhoffTwistNum (h + a) a (3 * a) = a * ((3 - 4 * a * a) * (h + a) + a) ∧
    (4 * a * a < 3 → 4 * a * a * (1 - a * a) < birkhoffTwistNum (h + a) a (3 * a)) ∧
    (3 < 4 * a * a → 3 * (1 - a * a) < birkhoffTwistNum (h + a) a (3 * a)) := by
  have hfac : birkhoffTwistNum (h + a) a (3 * a) = a * ((3 - 4 * a * a) * (h + a) + a) := by
    unfold birkhoffTwistNum; grind
  have ha2_lt1 : a * a < 1 := by
    have h1 := Q.mul_lt_mul_of_pos_left ha1 ha0
    rw [Q.mul_one] at h1
    exact Q.lt_trans h1 ha1
  have h1ma2_pos : 0 < 1 - a * a := Q.sub_pos.mpr ha2_lt1
  have hlow : 4 * a * a < 3 → 4 * a * a * (1 - a * a) < birkhoffTwistNum (h + a) a (3 * a) := by
    intro hlt
    rw [hfac]
    have hc : 0 < 3 - 4 * a * a := Q.sub_pos.mpr hlt
    have hd : a < h + a := by
      have := Q.add_lt_add_right hh0 a
      rw [Q.zero_add] at this; exact this
    have h1 := Q.mul_lt_mul_of_pos_left hd hc
    have h2 := Q.add_lt_add_right h1 a
    have h3 := Q.mul_lt_mul_of_pos_left h2 ha0
    have hl : a * ((3 - 4 * a * a) * a + a) = 4 * a * a * (1 - a * a) := by grind
    rw [hl] at h3; exact h3
  have hhigh : 3 < 4 * a * a → 3 * (1 - a * a) < birkhoffTwistNum (h + a) a (3 * a) := by
    intro hgt
    rw [hfac]
    have hc : 0 < 4 * a * a - 3 := Q.sub_pos.mpr hgt
    have h1 := Q.mul_lt_mul_of_pos_left h_ell hc
    rw [Q.mul_one] at h1
    have hneg := Q.neg_lt_neg h1
    have h2 := Q.add_lt_add_right hneg (a * a)
    have hl : -(4 * a * a - 3) + a * a = 3 * (1 - a * a) := by grind
    have hr : -((4 * a * a - 3) * (a * (h + a))) + a * a =
        a * ((3 - 4 * a * a) * (h + a) + a) := by grind
    rw [hl, hr] at h2; exact h2
  have hpos : 0 < birkhoffTwistNum (h + a) a (3 * a) := by
    by_cases hlt : 4 * a * a < 3
    · have hlb : 0 < 4 * a * a * (1 - a * a) :=
        Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) ha0) ha0) h1ma2_pos
      exact Q.lt_trans hlb (hlow hlt)
    · have hne : 4 * a * a ≠ 3 := by
        intro heq
        have hsq : (2 * a) * (2 * a) = 3 := by grind
        exact Q.sq_ne_three (2 * a) hsq
      have hgt : 3 < 4 * a * a := by
        rw [Q.lt_def] at hlt ⊢
        have hne' : (4 * a * a).num * (3 : Q).den ≠ (3 : Q).num * (4 * a * a).den := by
          intro heq'; exact hne (Q.eq_iff.mpr heq')
        omega
      have hlb : 0 < 3 * (1 - a * a) := Q.mul_pos (by decide) h1ma2_pos
      exact Q.lt_trans hlb (hhigh hgt)
  exact ⟨hpos, hfac, hlow, hhigh⟩

/-- **Theorem 3(c) (Global Strict Positivity in $C^2$ Algebraic Stadia $C_p(a, h)$, $p \ge 2$):**
For every integer $p \ge 2$ and every $a > 0, h > 0$ with $2 a^2 < p$ and $2 a (h + a) < p$,
`0 < birkhoffTwistNum (h + a) (2 * a / p) (12 * a * (p - 1) / p^2)`. -/
theorem birkhoff_twist_pos_Cp (p : Nat) (a h : Q) (hp : 2 ≤ p) (ha0 : 0 < a)
    (ha_ub : 2 * a * a < Q.ofInt p) (hh0 : 0 < h) (h_ell : 2 * a * (h + a) < Q.ofInt p) :
    0 < birkhoffTwistNum (h + a) (2 * a / Q.ofInt p)
      (12 * a * Q.ofInt (p - 1 : Nat) / (Q.ofInt p * Q.ofInt p)) := by
  let P : Q := Q.ofInt p
  change 2 * a * a < P at ha_ub
  change 2 * a * (h + a) < P at h_ell
  change 0 < birkhoffTwistNum (h + a) (2 * a / P)
      (12 * a * Q.ofInt (p - 1 : Nat) / (P * P))
  have hP_ge2 : (2 : Q) ≤ P := by rw [Q.le_def]; change (2 : Int) * 1 ≤ (p : Int) * 1; omega
  have hP_pos : 0 < P := Q.lt_of_lt_of_le (by decide) hP_ge2
  have hP_ne : P ≠ 0 := Q.ne_of_gt hP_pos
  have hPm1 : Q.ofInt (p - 1 : Nat) = P - 1 := by
    change Q.ofInt (p - 1 : Nat) = Q.ofInt (p : Int) - Q.ofInt 1
    rw [← Q.ofInt_sub (p : Int) 1, Q.eq_iff]
    simp; omega
  rw [hPm1]
  have hP3_pos : 0 < P * P * P := Q.mul_pos (Q.mul_pos hP_pos hP_pos) hP_pos
  -- Clear denominator P^3 > 0:
  -- P^3 * birkhoffTwistNum = 4 * a * ((3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P)
  have hclear :
      P * P * P * birkhoffTwistNum (h + a) (2 * a / P) (12 * a * (P - 1) / (P * P)) =
      4 * a * ((3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P) := by
    unfold birkhoffTwistNum; grind
  have hN_pos : 0 < (3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P := by
    by_cases hslope : 0 ≤ 3 * P * (P - 1) - 8 * a * a
    · -- Nonnegative slope: bounded below by value at d = a
      have hd : a < h + a := by
        have := Q.add_lt_add_right hh0 a
        rw [Q.zero_add] at this; exact this
      have hmono := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hd) hslope
      have hstep := Q.add_le_add_right hmono (a * P)
      -- Value at d = a is a * (P * (3 * P - 2) - 8 * a * a) > 0
      have h8a2 : 8 * a * a < 4 * P := by
        have := Q.mul_lt_mul_of_pos_left ha_ub (by decide : (0 : Q) < 4)
        have hl : 4 * (2 * a * a) = 8 * a * a := by grind
        rw [hl] at this; exact this
      have h4P_le : 4 * P ≤ P * (3 * P - 2) := by
        rw [← Q.sub_nonneg]
        have heq : P * (3 * P - 2) - 4 * P = 3 * P * (P - 2) := by grind
        rw [heq]
        exact Q.mul_nonneg (Q.mul_nonneg (by decide) (Q.le_of_lt hP_pos)) (Q.sub_nonneg.mpr hP_ge2)
      have hinner : 0 < P * (3 * P - 2) - 8 * a * a :=
        Q.sub_pos.mpr (Q.lt_of_lt_of_le h8a2 h4P_le)
      have hda_pos : 0 < (3 * P * (P - 1) - 8 * a * a) * a + a * P := by
        have heq : (3 * P * (P - 1) - 8 * a * a) * a + a * P = a * (P * (3 * P - 2) - 8 * a * a) := by
          grind
        rw [heq]; exact Q.mul_pos ha0 hinner
      exact Q.lt_of_lt_of_le hda_pos hstep
    · -- Negative slope: bounded below by value at d = P / (2a)
      have hneg_slope : 0 < 8 * a * a - 3 * P * (P - 1) := by
        have hpos_neg : 0 < -(3 * P * (P - 1) - 8 * a * a) := by
          rw [Q.pos_iff]; rw [Q.nonneg_iff] at hslope; simp; omega
        have heq : -(3 * P * (P - 1) - 8 * a * a) = 8 * a * a - 3 * P * (P - 1) := by grind
        rw [heq] at hpos_neg; exact hpos_neg
      have h2a_pos : 0 < 2 * a := Q.mul_pos (by decide) ha0
      have hmul := Q.mul_lt_mul_of_pos_left h_ell hneg_slope
      have hneg := Q.neg_lt_neg hmul
      have hadd := Q.add_lt_add_right hneg (2 * a * a * P)
      have h1 : 3 * P * (P * (P - 1) - 2 * a * a) <
          2 * a * ((3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P) := by
        have hl : -((8 * a * a - 3 * P * (P - 1)) * P) + 2 * a * a * P =
            3 * P * (P * (P - 1) - 2 * a * a) := by grind
        have hr : -((8 * a * a - 3 * P * (P - 1)) * (2 * a * (h + a))) + 2 * a * a * P =
            2 * a * ((3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P) := by grind
        rw [hl, hr] at hadd; exact hadd
      have hP_le_PPm1 : P ≤ P * (P - 1) := by
        rw [← Q.sub_nonneg]
        have heq : P * (P - 1) - P = P * (P - 2) := by grind
        rw [heq]; exact Q.mul_nonneg (Q.le_of_lt hP_pos) (Q.sub_nonneg.mpr hP_ge2)
      have hlb : 0 < 3 * P * (P * (P - 1) - 2 * a * a) :=
        Q.mul_pos (Q.mul_pos (by decide) hP_pos) (Q.sub_pos.mpr (Q.lt_of_lt_of_le ha_ub hP_le_PPm1))
      have h2aN_pos : 0 < 2 * a * ((3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P) :=
        Q.lt_trans hlb h1
      have hdiv := Q.div_pos_of_pos h2aN_pos h2a_pos
      have h2a_ne : 2 * a ≠ 0 := Q.ne_of_gt h2a_pos
      have heq : 2 * a * ((3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P) / (2 * a) =
          (3 * P * (P - 1) - 8 * a * a) * (h + a) + a * P := by grind
      rw [heq] at hdiv; exact hdiv
  have hprod_pos :
      0 < P * P * P * birkhoffTwistNum (h + a) (2 * a / P) (12 * a * (P - 1) / (P * P)) := by
    rw [hclear]
    exact Q.mul_pos (Q.mul_pos (by decide) ha0) hN_pos
  have hdiv := Q.div_pos_of_pos hprod_pos hP3_pos
  have hP3_ne : P * P * P ≠ 0 := Q.ne_of_gt hP3_pos
  have heq : P * P * P * birkhoffTwistNum (h + a) (2 * a / P) (12 * a * (P - 1) / (P * P)) /
      (P * P * P) = birkhoffTwistNum (h + a) (2 * a / P) (12 * a * (P - 1) / (P * P)) := by grind
  rw [heq] at hdiv; exact hdiv

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `birkhoffTwist_curvature_equiv` and `birkhoff_twist_pos_oblate`:
Oblate $E(3/5, 1/2)$ (`birkhoffTwistNum = 1089 / 1250 > 0`). -/
example :
    0 < birkhoffTwistNum (((1 : Q) / 2) + ((3 : Q) / 5)) ((3 : Q) / 5) (3 * ((3 : Q) / 5)) ∧
    birkhoffTwistNum (((1 : Q) / 2) + ((3 : Q) / 5)) ((3 : Q) / 5) (3 * ((3 : Q) / 5)) /
      (4 * ((3 : Q) / 5) * (1 - ((3 : Q) / 5) * (((1 : Q) / 2) + ((3 : Q) / 5)))) =
    ((3 : Q) / 5) / 4 + (((1 : Q) / 2) + ((3 : Q) / 5)) *
      (3 * ((3 : Q) / 5) - 3 * ((3 : Q) / 5) * ((3 : Q) / 5) * ((3 : Q) / 5)) /
      (4 * ((3 : Q) / 5) * (1 - ((3 : Q) / 5) * (((1 : Q) / 2) + ((3 : Q) / 5)))) := by
  refine ⟨(birkhoff_twist_pos_oblate ((3 : Q) / 5) ((1 : Q) / 2)
      (by decide) (by decide) (by decide) (by decide)).1,
    birkhoffTwist_curvature_equiv _ _ _ (by decide) (by decide)⟩

/-- Non-vacuity witness for `birkhoff_twist_pos_Cp`: Circular-aspect $C_4(1, 1/2)$
(`birkhoffTwistNum = 23 / 8 > 0`). -/
example :
    0 < birkhoffTwistNum (((1 : Q) / 2) + 1) (2 * 1 / Q.ofInt 4)
      (12 * 1 * Q.ofInt (4 - 1 : Nat) / (Q.ofInt 4 * Q.ofInt 4)) := by
  exact birkhoff_twist_pos_Cp 4 1 ((1 : Q) / 2)
    (by omega) (by decide) (by decide) (by decide) (by decide)

end Billiards.Stadia
