/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Stadia.Monodromy

/-!
# Part IV, Module 5: Generalized Donnay Threshold & Universal $C^2$ Collapse (`Billiards/Stadia/DonnayCollapse.lean`)

Formalizes **Theorem 5**:
- `phiQp0 p a = 8 / (p * a^2)`: vertical-chord focusing factor at the join $u = 0$ of $Q_p(a, h)$.
- `donnay_threshold_Qp`: for $p \ge 1, a > 0$, `phiQp0 p a < 2 ↔ 4 < p * a^2` (exact rational form
  of $a > a_{\mathrm{crit}}(p) = 2/\sqrt{p}$), with corollaries `donnay_threshold_ellipse` ($p = 2$:
  $a^2 > 2$) and `donnay_threshold_Q4` ($p = 4$: $a > 1$).
- `phiCp p a u`: exact rational vertical-chord focusing factor $\Phi_{C_p}(u)$ for $C^2$ stadia
  $C_p(a, h)$ ($p \ge 3$).
- `phiCpDenom_pos`: strict positivity of the denominator on the entire interval $u \in [0, 1]$.
- `donnay_collapse_Cp_endpoints`: for every $p \ge 3$ and every $a > 0$,
  $\Phi_{C_p}(0) = 0$ and $\Phi_{C_p}(1) = 4$, proving that $\Phi_{C_p}$ crosses $2$ on $(0, 1)$
  for *every* $a > 0$ (universal collapse $a_{\mathrm{crit}} = 0$ under $C^2$ smoothing).
-/

namespace Billiards.Stadia

open Billiards.NoSlip

/-- Vertical-chord focusing factor $\Phi_{Q_p}(0) = \frac{8}{p a^2}$ at the join $u = 0$ of the
curved-join stadium $Q_p(a, h)$. -/
def phiQp0 (p : Nat) (a : Q) : Q :=
  8 / ((Q.ofInt p) * a * a)

/-- **Theorem 5(a) (Generalized Donnay Threshold $a_{\mathrm{crit}}(p) = 2/\sqrt{p}$):**
For $p \ge 1$ and $a > 0$, $\Phi_{Q_p}(0) < 2 \iff 4 < p a^2$. -/
theorem donnay_threshold_Qp (p : Nat) (a : Q) (hp : 1 ≤ p) (ha : 0 < a) :
    phiQp0 p a < 2 ↔ 4 < (Q.ofInt p) * a * a := by
  unfold phiQp0
  have hp_pos : (0 : Q) < Q.ofInt p := by rw [Q.pos_iff]; simp; omega
  have hden_pos : 0 < (Q.ofInt p) * a * a := Q.mul_pos (Q.mul_pos hp_pos ha) ha
  have hden_ne : (Q.ofInt p) * a * a ≠ 0 := Q.ne_of_gt hden_pos
  have h2_pos : (0 : Q) < 2 := by decide
  constructor
  · intro hlt
    have h1 := Q.mul_lt_mul_of_pos_right hlt hden_pos
    rw [Q.div_mul_cancel hden_ne] at h1
    have h2 := Q.div_lt_div_of_pos_right h1 h2_pos
    have hl : (8 : Q) / 2 = 4 := by decide
    have hr : 2 * ((Q.ofInt p) * a * a) / 2 = (Q.ofInt p) * a * a := by grind
    rw [hl, hr] at h2; exact h2
  · intro hlt
    have h1 := Q.mul_lt_mul_of_pos_left hlt h2_pos
    have hl : (2 : Q) * 4 = 8 := by decide
    rw [hl] at h1
    have h2 := Q.div_lt_div_of_pos_right h1 hden_pos
    have hr : 2 * ((Q.ofInt p) * a * a) / ((Q.ofInt p) * a * a) = 2 := by grind
    rw [hr] at h2; exact h2

/-- **Corollary ($p = 2$, Classical Donnay Threshold $a_{\mathrm{crit}}(2) = \sqrt{2}$):**
For $a > 0$, $\Phi_E(0) < 2 \iff 2 < a^2$. -/
theorem donnay_threshold_ellipse (a : Q) (ha : 0 < a) :
    phiQp0 2 a < 2 ↔ 2 < a * a := by
  rw [donnay_threshold_Qp 2 a (by omega) ha]
  have h2 : (Q.ofInt (2 : Nat)) = 2 := rfl
  rw [h2]
  constructor
  · intro hlt
    have h1 := Q.div_lt_div_of_pos_right hlt (by decide : (0 : Q) < 2)
    have hl : (4 : Q) / 2 = 2 := by decide
    have hr : 2 * a * a / 2 = a * a := by grind
    rw [hl, hr] at h1; exact h1
  · intro hlt
    have h1 := Q.mul_lt_mul_of_pos_left hlt (by decide : (0 : Q) < 2)
    have hl : (2 : Q) * 2 = 4 := by decide
    have hr : 2 * (a * a) = 2 * a * a := by grind
    rw [hl, hr] at h1; exact h1

/-- **Corollary ($p = 4$, Circular Criticality $a_{\mathrm{crit}}(4) = 1$):**
For $a > 0$, $\Phi_{Q_4}(0) < 2 \iff 1 < a$. -/
theorem donnay_threshold_Q4 (a : Q) (ha : 0 < a) :
    phiQp0 4 a < 2 ↔ 1 < a := by
  rw [donnay_threshold_Qp 4 a (by omega) ha]
  have h4 : (Q.ofInt (4 : Nat)) = 4 := rfl
  rw [h4]
  constructor
  · intro hlt
    have h1 := Q.div_lt_div_of_pos_right hlt (by decide : (0 : Q) < 4)
    have hl : (4 : Q) / 4 = 1 := by decide
    have hr : 4 * a * a / 4 = a * a := by grind
    rw [hl, hr] at h1
    by_cases hgt : 1 < a
    · exact hgt
    · have hle : a ≤ 1 := by
        rw [Q.lt_def] at hgt; rw [Q.le_def]; omega
      have hsq : a * a ≤ 1 := by
        have hm := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt ha)
        rw [Q.mul_one] at hm
        exact Q.le_trans hm hle
      exact absurd (Q.lt_of_lt_of_le h1 hsq) (by decide)
  · intro hgt
    have hsq : 1 < a * a := by
      have hm := Q.mul_lt_mul_of_pos_left hgt ha
      rw [Q.mul_one] at hm
      exact Q.lt_trans hgt hm
    have hmul := Q.mul_lt_mul_of_pos_left hsq (by decide : (0 : Q) < 4)
    have hl : (4 : Q) * 1 = 4 := by decide
    have hr : 4 * (a * a) = 4 * a * a := by grind
    rw [hl, hr] at hmul; exact hmul

/-- Numerator of $\Phi_{C_p}(u) = \frac{4p u^{p-2}(2(p-1) + (2-p)u^p)}{p^2 u^{2p-2} + 4a^2(1 - u^p)}$. -/
def phiCpNum (p : Nat) (u : Q) : Q :=
  4 * (Q.ofInt p) * (u ^ (p - 2)) * (2 * (Q.ofInt (p - 1 : Nat)) + (2 - Q.ofInt p) * (u ^ p))

/-- Denominator of $\Phi_{C_p}(u)$. -/
def phiCpDenom (p : Nat) (a u : Q) : Q :=
  (Q.ofInt p) * (Q.ofInt p) * (u ^ (2 * p - 2)) + 4 * a * a * (1 - u ^ p)

/-- Exact rational vertical-chord focusing factor $\Phi_{C_p}(u)$ for $C^2$ stadia $C_p(a, h)$. -/
def phiCp (p : Nat) (a u : Q) : Q :=
  phiCpNum p u / phiCpDenom p a u

private theorem q_pow_zero_base {n : Nat} (hn : 1 ≤ n) : (0 : Q) ^ n = 0 := by
  cases n with
  | zero => omega
  | succ m => rw [Q.pow_succ, Q.mul_zero]

private theorem q_pow_one_base (n : Nat) : (1 : Q) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Q.pow_succ, ih, Q.mul_one]

private theorem q_pow_nonneg {u : Q} (hu : 0 ≤ u) (n : Nat) : 0 ≤ u ^ n := by
  induction n with
  | zero => rw [Q.pow_zero]; decide
  | succ m ih => rw [Q.pow_succ]; exact Q.mul_nonneg ih hu

private theorem q_pow_le_one {u : Q} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : Nat) : u ^ n ≤ 1 := by
  induction n with
  | zero => rw [Q.pow_zero]; decide
  | succ m ih =>
    rw [Q.pow_succ]
    have h1 := Q.mul_le_mul_of_nonneg_right ih hu0
    rw [Q.one_mul] at h1
    exact Q.le_trans h1 hu1

private theorem q_pow_lt_one {u : Q} (hu0 : 0 ≤ u) (hu1 : u < 1) {n : Nat} (hn : 1 ≤ n) :
    u ^ n < 1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Q.pow_succ]
    have hm : u ^ m ≤ 1 := q_pow_le_one hu0 (Q.le_of_lt hu1) m
    have h1 := Q.mul_le_mul_of_nonneg_right hm hu0
    rw [Q.one_mul] at h1
    exact Q.lt_of_le_of_lt h1 hu1

/-- **Well-definedness on $[0, 1]$:** For all $p \ge 3$, $a > 0$, and $0 \le u \le 1$,
the denominator of $\Phi_{C_p}(u)$ is strictly positive. -/
theorem phiCpDenom_pos (p : Nat) (a u : Q) (hp : 3 ≤ p) (ha : 0 < a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < phiCpDenom p a u := by
  unfold phiCpDenom
  have hp_pos : (0 : Q) < Q.ofInt p := by rw [Q.pos_iff]; simp; omega
  have hp2_pos : 0 < (Q.ofInt p) * (Q.ofInt p) := Q.mul_pos hp_pos hp_pos
  by_cases heq : u = 1
  · subst heq
    rw [q_pow_one_base, q_pow_one_base, Q.mul_one, Q.sub_self, Q.mul_zero, Q.add_zero]
    exact hp2_pos
  · have hult : u < 1 := by
      rw [Q.le_def] at hu1; rw [Q.lt_def]
      have hne : u.num * (1 : Q).den ≠ (1 : Q).num * u.den := by
        intro h; exact heq (Q.eq_iff.mpr h)
      omega
    have hup_lt1 : u ^ p < 1 := q_pow_lt_one hu0 hult (by omega)
    have hterm1 : 0 ≤ (Q.ofInt p) * (Q.ofInt p) * (u ^ (2 * p - 2)) :=
      Q.mul_nonneg (Q.le_of_lt hp2_pos) (q_pow_nonneg hu0 _)
    have hterm2 : 0 < 4 * a * a * (1 - u ^ p) :=
      Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) ha) ha) (Q.sub_pos.mpr hup_lt1)
    have hadd := Q.add_le_add_right hterm1 (4 * a * a * (1 - u ^ p))
    rw [Q.zero_add] at hadd
    exact Q.lt_of_lt_of_le hterm2 hadd

/-- **Theorem 5(b) (Universal Collapse of the Donnay Window under $C^2$ Smoothing):**
For every integer $p \ge 3$ and every aspect ratio $a > 0$,
$\Phi_{C_p}(0) = 0$ and $\Phi_{C_p}(1) = 4$. -/
theorem donnay_collapse_Cp_endpoints (p : Nat) (a : Q) (hp : 3 ≤ p) (ha : 0 < a) :
    phiCp p a 0 = 0 ∧ phiCp p a 1 = 4 := by
  have hp_pos : (0 : Q) < Q.ofInt p := by rw [Q.pos_iff]; simp; omega
  have hp_ne : Q.ofInt p ≠ 0 := Q.ne_of_gt hp_pos
  have _hden0_pos : 0 < phiCpDenom p a 0 := phiCpDenom_pos p a 0 hp ha (by decide) (by decide)
  constructor
  · unfold phiCp phiCpNum
    rw [q_pow_zero_base (by omega : 1 ≤ p - 2)]
    rw [Q.mul_zero, Q.zero_mul, Q.zero_div]
  · unfold phiCp phiCpNum phiCpDenom
    rw [q_pow_one_base, q_pow_one_base, q_pow_one_base]
    have hPm1 : Q.ofInt (p - 1 : Nat) = Q.ofInt p - 1 := by
      rw [Q.eq_iff]; simp only [Q.ofInt_num, Q.ofInt_den]
      have : Q.ofInt p - 1 = Q.ofInt ((p : Int) - 1) := (Q.ofInt_sub (p : Int) 1).symm
      rw [this]; simp; omega
    rw [hPm1]
    grind

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `donnay_threshold_ellipse`: $p = 2, a = 3/2$ ($a^2 = 9/4 > 2$,
above Donnay's $\sqrt{2}$ threshold). -/
example : phiQp0 2 ((3 : Q) / 2) < 2 :=
  (donnay_threshold_ellipse ((3 : Q) / 2) (by decide)).mpr (by decide)

/-- Non-vacuity witness for `donnay_threshold_Q4`: $p = 4, a = 1$ (critical: $\Phi_{Q_4}(0) = 2$),
and $a = 6/5$ ($\Phi_{Q_4}(0) < 2$). -/
example : phiQp0 4 1 = 2 ∧ phiQp0 4 ((6 : Q) / 5) < 2 :=
  ⟨by decide, (donnay_threshold_Q4 ((6 : Q) / 5) (by decide)).mpr (by decide)⟩

/-- Non-vacuity witness for `donnay_collapse_Cp_endpoints` & `phiCpDenom_pos`: $p = 3, a = 1$. -/
example : (phiCp 3 1 0 = 0 ∧ phiCp 3 1 1 = 4) ∧ 0 < phiCpDenom 3 1 ((1 : Q) / 2) :=
  ⟨donnay_collapse_Cp_endpoints 3 1 (by omega) (by decide),
   phiCpDenom_pos 3 1 ((1 : Q) / 2) (by omega) (by decide) (by decide) (by decide)⟩

end Billiards.Stadia
