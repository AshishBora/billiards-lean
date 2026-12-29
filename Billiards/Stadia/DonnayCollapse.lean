/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Stadia.Monodromy

/-!
# Part IV, Module 5: Generalized Donnay Threshold & Ray-Admissible $C^2$ Collapse (`Billiards/Stadia/DonnayCollapse.lean`)

Formalizes **Theorem 6.1** (exact ray-admissible Donnay threshold in $Q_p(a,h)$ and exact $p = 3$
ray-admissibility dichotomy in $C^2$-smooth stadia $C_p(a,h)$):
- `phiQp0 p a = 8 / (p * a^2)`: vertical-chord focusing factor at the join $u = 0$ of $Q_p(a, h)$.
- `donnay_threshold_Qp`: for $p \ge 1, a > 0$, `phiQp0 p a < 2 ↔ 4 < p * a^2` (exact rational form
  of $a > 2/\sqrt{p}$), with corollaries `donnay_threshold_ellipse` ($p = 2$: $a^2 > 2$) and
  `donnay_threshold_Q4` ($p = 4$: $a > 1$).
- `qpDerivNum_pos`: for all rational $p \ge 5/3$ and $s \in (0, 1)$, the monotonicity numerator
  $p(3p - 5) + (p - 3)(p - 2)s$ of $\frac{d}{d(u^2)} \ln a_{Q_p}^2(u)$ is strictly positive
  (whereas at $p = 8/5 < 5/3$ it is negative at $s = 0$, permitting crossings below $4/p$).
- `donnay_Qp_admissibility_identity`: at any crossing $\Phi_{Q_p}(u) = 2$, the ray-admissibility
  height drop satisfies $a u m = y + \frac{2(p-2)}{p} \frac{u^2}{y^{p-1}}$ (in particular, $a u m = y < 1 + y$
  automatically for elliptical stadia $p = 2$).
- `phiCp p a u`, `phiCpDenom_pos`, `donnay_collapse_Cp_endpoints`: exact rational focusing factor
  $\Phi_{C_p}(u)$ for $C_p(a, h)$ ($p \ge 3$), strict denominator positivity on $[0, 1]$, and
  endpoint values $\Phi_{C_p}(0) = 0, \Phi_{C_p}(1) = 4$.
- `donnay_Cp_admissibility_identity`: at any crossing $\Phi_{C_p}(u) = 2$ ($p \ge 3$),
  $a u m = (p - 1) y$ identically!
- `donnay_Cp_admissible_iff`: consequently, strict ray admissibility $a u m < 1 + y$ holds iff
  $(p - 2) y < 1$.
- `donnay_C3_always_admissible`: for $p = 3$ (cubic $C^2$ stadium), every crossing with $0 < y < 1$
  is automatically strictly ray-admissible ($a u m = 2 y < 1 + y$) for every $a > 0$!
- `donnay_C4_admissible_iff` and `donnay_C4_a1_inadmissible`: for $p = 4$ (quartic $C^2$ stadium),
  strict ray admissibility holds iff $y < 1/2$ (equivalently $u^4 > 3/4$, i.e., $a^4 > 432$); in
  particular, at circular aspect ratio $a = 1$, every crossing satisfies $u^2 < 1/12$, $y > 1/2$,
  and $a u m = 3 y > 1 + y$ (inadmissible).
-/

namespace Billiards.Stadia

open Billiards.NoSlip

private theorem q_mul_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Q.mul_eq_zero.mp h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

private theorem q_div_ne_zero {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h
  have h1 : (a / b) * b = 0 * b := congrArg (· * b) h
  rw [Q.div_mul_cancel hb, Q.zero_mul] at h1
  exact ha h1

/-- Vertical-chord focusing factor $\Phi_{Q_p}(0) = \frac{8}{p a^2}$ at the join $u = 0$ of the
curved-join stadium $Q_p(a, h)$. -/
def phiQp0 (p : Nat) (a : Q) : Q :=
  8 / ((Q.ofInt p) * a * a)

/-- **Theorem 6.1(1a) (Join-Endpoint Criterion in $Q_p$):**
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

/-- **Corollary ($p = 4$, Circular Join-Criticality $a_{\mathrm{crit}}(4) = 1$):**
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

/-- Numerator of $\frac{d}{ds} \ln a_{Q_p}^2(s)$ ($s = u^2$): $p(3p - 5) + (p - 3)(p - 2)s$. -/
def qpDerivNum (p s : Q) : Q :=
  p * (3 * p - 5) + (p - 3) * (p - 2) * s

/-- **Theorem 6.1(1b) (Exact Monotonicity Threshold $p \ge 5/3$ in $Q_p$):**
For every rational $p \ge 5/3$ and $s \in (0, 1)$, the derivative numerator `qpDerivNum p s` is
strictly positive, so $a_{Q_p}^2(u)$ is strictly increasing on $(0, 1)$ with infimum $4/p$. -/
theorem qpDerivNum_pos (p s : Q) (hp : (5 : Q) / 3 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    0 < qpDerivNum p s := by
  unfold qpDerivNum
  have h1ms : 0 < 1 - s := Q.sub_pos.mpr hs1
  have hp_pos : 0 < p := Q.lt_of_lt_of_le (by decide : (0 : Q) < 5 / 3) hp
  have h3p5 : 0 ≤ 3 * p - 5 := by
    have h1 := Q.mul_le_mul_of_nonneg_left hp (by decide : (0 : Q) ≤ 3)
    have h2 : (3 : Q) * ((5 : Q) / 3) = 5 := by decide
    rw [h2] at h1
    exact Q.sub_nonneg.mpr h1
  have hpm1 : 0 < p - 1 := Q.sub_pos.mpr (Q.lt_of_lt_of_le (by decide : (1 : Q) < 5 / 3) hp)
  have h2pm3 : 0 < 2 * p - 3 := by
    have h1 := Q.mul_le_mul_of_nonneg_left hp (by decide : (0 : Q) ≤ 2)
    have h2 : (2 : Q) * ((5 : Q) / 3) = 10 / 3 := by decide
    rw [h2] at h1
    exact Q.sub_pos.mpr (Q.lt_of_lt_of_le (by decide : (3 : Q) < 10 / 3) h1)
  have hdecomp : p * (3 * p - 5) + (p - 3) * (p - 2) * s =
      p * (3 * p - 5) * (1 - s) + 2 * (p - 1) * (2 * p - 3) * s := by grind
  rw [hdecomp]
  have hterm1 : 0 ≤ p * (3 * p - 5) * (1 - s) :=
    Q.mul_nonneg (Q.mul_nonneg (Q.le_of_lt hp_pos) h3p5) (Q.le_of_lt h1ms)
  have hterm2 : 0 < 2 * (p - 1) * (2 * p - 3) * s :=
    Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) hpm1) h2pm3) hs0
  have hadd := Q.add_le_add_right hterm1 (2 * (p - 1) * (2 * p - 3) * s)
  rw [Q.zero_add] at hadd
  exact Q.lt_of_lt_of_le hterm2 hadd

/-- **Theorem 6.1(1c) (Exact Ray-Admissibility Identity in $Q_p$):**
At any crossing $\Phi_{Q_p}(u) = 2$ (algebraically $a^2 p^2 y^{2p - 2} = 4(p + (p - 3)u^2)$ with
$y \cdot y^{p - 1} = 1 - u^2$, $t = \frac{2u}{a p y^{p - 1}}$, $m = \frac{1 - t^2}{2t}$),
the vertical drop $a u m$ satisfies the exact identity
$a u m = y + \frac{2(p - 2)}{p} \frac{u^2}{y^{p - 1}}$. -/
theorem donnay_Qp_admissibility_identity (p a u y ypm1 : Q)
    (hp : p ≠ 0) (ha : a ≠ 0) (hu : u ≠ 0) (hypm1 : ypm1 ≠ 0)
    (hy_rel : y * ypm1 = 1 - u * u)
    (hcross : a * a * p * p * ypm1 * ypm1 = 4 * (p + (p - 3) * (u * u))) :
    let t := 2 * u / (a * p * ypm1)
    let m := (1 - t * t) / (2 * t)
    a * u * m = y + 2 * (p - 2) * (u * u) / (p * ypm1) := by
  intro t m
  have h2ne : (2 : Q) ≠ 0 := by decide
  have h4ne : (4 : Q) ≠ 0 := by decide
  have hden_ne : a * p * ypm1 ≠ 0 := q_mul_ne_zero (q_mul_ne_zero ha hp) hypm1
  have ht_ne : t ≠ 0 := q_div_ne_zero (q_mul_ne_zero h2ne hu) hden_ne
  have h2t_ne : 2 * t ≠ 0 := q_mul_ne_zero h2ne ht_ne
  have hpy_ne : p * ypm1 ≠ 0 := q_mul_ne_zero hp hypm1
  have ht_mul : t * (a * p * ypm1) = 2 * u := Q.div_mul_cancel hden_ne
  have hm_mul : m * (2 * t) = 1 - t * t := Q.div_mul_cancel h2t_ne
  let q := 2 * (p - 2) * (u * u) / (p * ypm1)
  have hq_mul : q * (p * ypm1) = 2 * (p - 2) * (u * u) := Q.div_mul_cancel hpy_ne
  -- Multiply both sides by (2 * t) * (a * p * ypm1)^2 * (p * ypm1) ≠ 0
  have hfactor_ne : (2 * t) * (a * p * ypm1) * (a * p * ypm1) * (p * ypm1) ≠ 0 :=
    q_mul_ne_zero (q_mul_ne_zero (q_mul_ne_zero h2t_ne hden_ne) hden_ne) hpy_ne
  apply Q.mul_right_cancel hfactor_ne
  change (a * u * m) * ((2 * t) * (a * p * ypm1) * (a * p * ypm1) * (p * ypm1)) =
      (y + q) * ((2 * t) * (a * p * ypm1) * (a * p * ypm1) * (p * ypm1))
  -- Now purely polynomial in t, m, q, p, a, u, y, ypm1!
  have h1 : (a * u * m) * ((2 * t) * (a * p * ypm1) * (a * p * ypm1) * (p * ypm1)) =
      a * u * (m * (2 * t)) * (a * p * ypm1) * (a * p * ypm1) * (p * ypm1) := by grind
  rw [h1, hm_mul]
  have h2 : (1 - t * t) * (a * p * ypm1) * (a * p * ypm1) =
      (a * p * ypm1) * (a * p * ypm1) - (t * (a * p * ypm1)) * (t * (a * p * ypm1)) := by grind
  have h3 : a * u * (1 - t * t) * (a * p * ypm1) * (a * p * ypm1) * (p * ypm1) =
      a * u * ((1 - t * t) * (a * p * ypm1) * (a * p * ypm1)) * (p * ypm1) := by grind
  rw [h3, h2, ht_mul]
  have h4 : (y + q) * ((2 * t) * (a * p * ypm1) * (a * p * ypm1) * (p * ypm1)) =
      2 * (t * (a * p * ypm1)) * (a * p * ypm1) * (y * (p * ypm1) + q * (p * ypm1)) := by grind
  rw [h4, ht_mul, hq_mul]
  clear h1 h2 h3 h4 ht_mul hm_mul hq_mul hfactor_ne hden_ne ht_ne h2t_ne hpy_ne h2ne h4ne hp ha hu hypm1 q t m
  grind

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

private theorem q_pow_pos {u : Q} (hu : 0 < u) (n : Nat) : 0 < u ^ n := by
  induction n with
  | zero => rw [Q.pow_zero]; decide
  | succ m ih => rw [Q.pow_succ]; exact Q.mul_pos ih hu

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

private theorem q_pow_add (u : Q) (m n : Nat) : u ^ (m + n) = (u ^ m) * (u ^ n) := by
  induction n with
  | zero => simp [Q.pow_zero, Q.mul_one]
  | succ k ih =>
    have h1 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, Q.pow_succ, Q.pow_succ, ih]
    grind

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

/-- **Endpoint Values of $\Phi_{C_p}$:**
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

/-- **Theorem 6.1(2a) (Exact Ray-Admissibility Identity in $C_p$):**
At any interior point $u \in (0, 1)$ of $C_p(a, h)$ ($p \ge 3$, $y > 0$, $y^2 = 1 - u^p$), with
$t = \frac{p u^{p-1}}{2 a y}$ and $m = \frac{1 - t^2}{2t}$, the crossing equation
$\Phi_{C_p}(u) = 2$ is algebraically equivalent to the exact identity
$a \cdot u \cdot m = (p - 1) y$. -/
theorem donnay_Cp_admissibility_identity (p : Nat) (a u y : Q)
    (hp : 3 ≤ p) (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1) (hy : 0 < y)
    (hy2 : y * y = 1 - u ^ p) :
    let t := (Q.ofInt p) * (u ^ (p - 1)) / (2 * a * y)
    let m := (1 - t * t) / (2 * t)
    phiCp p a u = 2 ↔ a * u * m = (Q.ofInt (p - 1 : Nat)) * y := by
  intro t m
  have hp_pos : (0 : Q) < Q.ofInt p := by rw [Q.pos_iff]; simp; omega
  have hp_ne : Q.ofInt p ≠ 0 := Q.ne_of_gt hp_pos
  have ha_ne : a ≠ 0 := Q.ne_of_gt ha
  have hu_ne : u ≠ 0 := Q.ne_of_gt hu0
  have hy_ne : y ≠ 0 := Q.ne_of_gt hy
  have hden_pos : 0 < phiCpDenom p a u :=
    phiCpDenom_pos p a u hp ha (Q.le_of_lt hu0) (Q.le_of_lt hu1)
  have hden_ne : phiCpDenom p a u ≠ 0 := Q.ne_of_gt hden_pos
  have h2ay_ne : 2 * a * y ≠ 0 := q_mul_ne_zero (q_mul_ne_zero (by decide) ha_ne) hy_ne
  have hupm2_ne : u ^ (p - 2) ≠ 0 := Q.ne_of_gt (q_pow_pos hu0 (p - 2))
  have hupm1_ne : u ^ (p - 1) ≠ 0 := Q.ne_of_gt (q_pow_pos hu0 (p - 1))
  have ht_ne : t ≠ 0 := q_div_ne_zero (q_mul_ne_zero hp_ne hupm1_ne) h2ay_ne
  have h2t_ne : 2 * t ≠ 0 := q_mul_ne_zero (by decide) ht_ne
  have hPm1 : Q.ofInt (p - 1 : Nat) = Q.ofInt p - 1 := by
    rw [Q.eq_iff]; simp only [Q.ofInt_num, Q.ofInt_den]
    have : Q.ofInt p - 1 = Q.ofInt ((p : Int) - 1) := (Q.ofInt_sub (p : Int) 1).symm
    rw [this]; simp; omega
  have hpow1 : u ^ (p - 1) = (u ^ (p - 2)) * u := by
    have h1 : u ^ (p - 1) = u ^ ((p - 2) + 1) := congrArg (u ^ ·) (by omega)
    rw [h1, Q.pow_succ]
  have hpow2 : u ^ p = (u ^ (p - 1)) * u := by
    have h1 : u ^ p = u ^ ((p - 1) + 1) := congrArg (u ^ ·) (by omega)
    rw [h1, Q.pow_succ]
  have hpow3 : u ^ (2 * p - 2) = (u ^ (p - 1)) * (u ^ (p - 1)) := by
    have h1 : u ^ (2 * p - 2) = u ^ ((p - 1) + (p - 1)) := congrArg (u ^ ·) (by omega)
    rw [h1, q_pow_add]
  have ht_mul : t * (2 * a * y) = (Q.ofInt p) * (u ^ (p - 1)) := Q.div_mul_cancel h2ay_ne
  have hm_mul : m * (2 * t) = 1 - t * t := Q.div_mul_cancel h2t_ne
  -- Key polynomial identity after multiplying (a * u * m - (p - 1) * y) by (2 * t) * (2 * a * y)^2:
  have hkey : (a * u * m - (Q.ofInt (p - 1 : Nat)) * y) * ((2 * t) * (2 * a * y) * (2 * a * y)) =
      a * u * (2 * phiCpDenom p a u - phiCpNum p u) / 2 := by
    have h2ne : (2 : Q) ≠ 0 := by decide
    apply Q.mul_right_cancel h2ne
    rw [Q.div_mul_cancel h2ne]
    -- Expand LHS using hm_mul and ht_mul
    have hlhs : (a * u * m - (Q.ofInt (p - 1 : Nat)) * y) * ((2 * t) * (2 * a * y) * (2 * a * y)) * 2 =
        2 * a * u * ((1 - t * t) * (2 * a * y) * (2 * a * y)) -
        4 * (Q.ofInt (p - 1 : Nat)) * y * (t * (2 * a * y)) * (2 * a * y) := by
      have hsub1 : (a * u * m) * ((2 * t) * (2 * a * y) * (2 * a * y)) * 2 =
          2 * a * u * ((m * (2 * t)) * (2 * a * y) * (2 * a * y)) := by grind
      rw [Q.sub_mul, Q.sub_mul, hsub1, hm_mul]
      grind
    rw [hlhs]
    have h1mt2 : (1 - t * t) * (2 * a * y) * (2 * a * y) =
        (2 * a * y) * (2 * a * y) - (t * (2 * a * y)) * (t * (2 * a * y)) := by grind
    rw [h1mt2, ht_mul]
    unfold phiCpNum phiCpDenom
    rw [hpow3, hpow2, hpow1, hPm1]
    rw [hpow2, hpow1] at hy2
    clear hlhs h1mt2 ht_mul hm_mul hpow1 hpow2 hpow3 hPm1 h2ne h2t_ne ht_ne hupm1_ne hupm2_ne h2ay_ne hden_ne hden_pos hy_ne hu_ne ha_ne hp_ne hp_pos hp ha hu0 hu1 hy t m
    grind
  have hscale_ne : (2 * t) * (2 * a * y) * (2 * a * y) ≠ 0 :=
    q_mul_ne_zero (q_mul_ne_zero h2t_ne h2ay_ne) h2ay_ne
  have hau_ne : a * u ≠ 0 := q_mul_ne_zero ha_ne hu_ne
  constructor
  · intro hphi
    have hcross : phiCpNum p u = 2 * phiCpDenom p a u := by
      unfold phiCp at hphi
      have h1 : (phiCpNum p u / phiCpDenom p a u) * phiCpDenom p a u = 2 * phiCpDenom p a u :=
        congrArg (· * phiCpDenom p a u) hphi
      rw [Q.div_mul_cancel hden_ne] at h1
      exact h1
    rw [hcross, Q.sub_self, Q.mul_zero, Q.zero_div] at hkey
    have hzero : a * u * m - (Q.ofInt (p - 1 : Nat)) * y = 0 := by
      rcases Q.mul_eq_zero.mp hkey with h | h
      · exact h
      · exact absurd h hscale_ne
    exact Q.sub_eq_zero.mp hzero
  · intro haum
    have hzero : a * u * m - (Q.ofInt (p - 1 : Nat)) * y = 0 := Q.sub_eq_zero.mpr haum
    rw [hzero, Q.zero_mul] at hkey
    have hnum_zero : a * u * (2 * phiCpDenom p a u - phiCpNum p u) = 0 := by
      have h1 := congrArg (· * 2) hkey.symm
      dsimp only at h1
      rw [Q.div_mul_cancel (by decide : (2 : Q) ≠ 0), Q.zero_mul] at h1
      exact h1
    have hdiff_zero : 2 * phiCpDenom p a u - phiCpNum p u = 0 := by
      rcases Q.mul_eq_zero.mp hnum_zero with h | h
      · exact absurd h hau_ne
      · exact h
    have hcross : phiCpNum p u = 2 * phiCpDenom p a u := (Q.sub_eq_zero.mp hdiff_zero).symm
    unfold phiCp
    rw [hcross, Q.mul_div_cancel hden_ne]

/-- **Theorem 6.1(2b) (Exact Ray-Admissibility Criterion in $C_p$):**
At any crossing $\Phi_{C_p}(u) = 2$ ($p \ge 3$), strict ray admissibility $a u m < 1 + y$ holds
if and only if $(p - 2) y < 1$. -/
theorem donnay_Cp_admissible_iff (p : Nat) (a u y : Q)
    (hp : 3 ≤ p) (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1) (hy : 0 < y)
    (hy2 : y * y = 1 - u ^ p) (hphi : phiCp p a u = 2) :
    let t := (Q.ofInt p) * (u ^ (p - 1)) / (2 * a * y)
    let m := (1 - t * t) / (2 * t)
    a * u * m < 1 + y ↔ (Q.ofInt (p - 2 : Nat)) * y < 1 := by
  intro t m
  have hid := (donnay_Cp_admissibility_identity p a u y hp ha hu0 hu1 hy hy2).mp hphi
  change a * u * m = (Q.ofInt (p - 1 : Nat)) * y at hid
  rw [hid]
  have hPm1 : Q.ofInt (p - 1 : Nat) = Q.ofInt (p - 2 : Nat) + 1 := by
    rw [Q.eq_iff]; simp only [Q.ofInt_num, Q.ofInt_den]
    have : Q.ofInt (p - 2 : Nat) + 1 = Q.ofInt (((p - 2 : Nat) : Int) + 1) :=
      (Q.ofInt_add ((p - 2 : Nat) : Int) 1).symm
    rw [this]; simp; omega
  rw [hPm1]
  have hstep : (Q.ofInt (p - 2 : Nat) + 1) * y = (Q.ofInt (p - 2 : Nat)) * y + y := by grind
  rw [hstep]
  constructor
  · intro h
    have h1 := Q.add_lt_add_right h (-y)
    have hl : (Q.ofInt (p - 2 : Nat)) * y + y + -y = (Q.ofInt (p - 2 : Nat)) * y := by grind
    have hr : 1 + y + -y = 1 := by grind
    rw [hl, hr] at h1; exact h1
  · intro h
    exact Q.add_lt_add_right h y

/-- **Theorem 6.1(2c) (Universal Ray-Admissible Collapse in $C_3(a, h)$):**
For $p = 3$ and every aspect ratio $a > 0$, any interior crossing $\Phi_{C_3}(u) = 2$ with
$y > 0, y^2 = 1 - u^3$ automatically satisfies strict ray admissibility $a u m = 2 y < 1 + y$. -/
theorem donnay_C3_always_admissible (a u y : Q)
    (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1) (hy : 0 < y)
    (hy2 : y * y = 1 - u ^ 3) (hphi : phiCp 3 a u = 2) :
    let t := (Q.ofInt 3) * (u ^ 2) / (2 * a * y)
    let m := (1 - t * t) / (2 * t)
    a * u * m < 1 + y := by
  intro t m
  have hiff := donnay_Cp_admissible_iff 3 a u y (by omega) ha hu0 hu1 hy hy2 hphi
  change a * u * m < 1 + y ↔ (Q.ofInt (3 - 2 : Nat)) * y < 1 at hiff
  apply hiff.mpr
  have h1 : (Q.ofInt (3 - 2 : Nat)) * y = y := by
    have : (Q.ofInt (3 - 2 : Nat)) = 1 := rfl
    rw [this, Q.one_mul]
  rw [h1]
  have hu3_pos : 0 < u ^ 3 := q_pow_pos hu0 3
  have hy2_lt1 : y * y < 1 := by
    rw [hy2]
    have h1' := Q.add_lt_add_right (Q.neg_lt_neg hu3_pos) 1
    have hr : -(0 : Q) + 1 = 1 := by decide
    have hl : -(u ^ 3) + 1 = 1 - u ^ 3 := by grind
    rw [hr, hl] at h1'; exact h1'
  by_cases hylt : y < 1
  · exact hylt
  · have hyle : 1 ≤ y := by rw [Q.lt_def] at hylt; rw [Q.le_def]; omega
    have hsq : 1 ≤ y * y := by
      have hm2 := Q.mul_le_mul_of_nonneg_right hyle (Q.le_of_lt hy)
      rw [Q.one_mul] at hm2
      exact Q.le_trans hyle hm2
    exact absurd (Q.lt_of_le_of_lt hsq hy2_lt1) (by decide)

/-- **Theorem 6.1(2d) (Exact Quartic Admissibility Threshold $y < 1/2$):**
For $p = 4$, at any crossing $\Phi_{C_4}(u) = 2$, strict ray admissibility holds iff $y < 1/2$. -/
theorem donnay_C4_admissible_iff (a u y : Q)
    (ha : 0 < a) (hu0 : 0 < u) (hu1 : u < 1) (hy : 0 < y)
    (hy2 : y * y = 1 - u ^ 4) (hphi : phiCp 4 a u = 2) :
    let t := (Q.ofInt 4) * (u ^ 3) / (2 * a * y)
    let m := (1 - t * t) / (2 * t)
    a * u * m < 1 + y ↔ y < (1 : Q) / 2 := by
  intro t m
  have hiff := donnay_Cp_admissible_iff 4 a u y (by omega) ha hu0 hu1 hy hy2 hphi
  change a * u * m < 1 + y ↔ (Q.ofInt (4 - 2 : Nat)) * y < 1 at hiff
  rw [hiff]
  have h2 : (Q.ofInt (4 - 2 : Nat)) = 2 := rfl
  rw [h2]
  constructor
  · intro h
    have h1 := Q.div_lt_div_of_pos_right h (by decide : (0 : Q) < 2)
    have hl : 2 * y / 2 = y := by grind
    rw [hl] at h1; exact h1
  · intro h
    have h1 := Q.mul_lt_mul_of_pos_left h (by decide : (0 : Q) < 2)
    have hr : (2 : Q) * ((1 : Q) / 2) = 1 := by decide
    rw [hr] at h1; exact h1

/-- **Circular Quartic Inadmissibility ($C_4(1, h)$):**
At $a = 1$, any crossing $\Phi_{C_4}(u) = 2$ on $(0, 1)$ satisfies $u^2 < 1/12$ and $1 \cdot u \cdot m > 1 + y$. -/
theorem donnay_C4_a1_inadmissible (u y : Q)
    (hu0 : 0 < u) (hu1 : u < 1) (hy : 0 < y)
    (hy2 : y * y = 1 - u ^ 4) (hphi : phiCp 4 1 u = 2) :
    let t := (Q.ofInt 4) * (u ^ 3) / (2 * 1 * y)
    let m := (1 - t * t) / (2 * t)
    u * u < (1 : Q) / 12 ∧ 1 + y < 1 * u * m := by
  intro t m
  have hden_pos : 0 < phiCpDenom 4 1 u :=
    phiCpDenom_pos 4 1 u (by omega) (by decide) (Q.le_of_lt hu0) (Q.le_of_lt hu1)
  have hden_ne : phiCpDenom 4 1 u ≠ 0 := Q.ne_of_gt hden_pos
  have hcross : phiCpNum 4 u = 2 * phiCpDenom 4 1 u := by
    unfold phiCp at hphi
    have h1 : (phiCpNum 4 u / phiCpDenom 4 1 u) * phiCpDenom 4 1 u = 2 * phiCpDenom 4 1 u :=
      congrArg (· * phiCpDenom 4 1 u) hphi
    rw [Q.div_mul_cancel hden_ne] at h1
    exact h1
  unfold phiCpNum phiCpDenom at hcross
  have hu2 : u ^ (4 - 2) = u * u := by
    have : 4 - 2 = 2 := rfl
    rw [this, Q.pow_succ, Q.pow_succ, Q.pow_zero, Q.one_mul]
  have hu4 : u ^ 4 = (u * u) * (u * u) := by
    have : (4 : Nat) = 2 + 2 := rfl
    rw [this, q_pow_add, Q.pow_succ, Q.pow_succ, Q.pow_zero, Q.one_mul]
  have hu6 : u ^ (2 * 4 - 2) = (u * u) * (u * u) * (u * u) := by
    have : 2 * 4 - 2 = 4 + 2 := rfl
    rw [this, q_pow_add, hu4, Q.pow_succ, Q.pow_succ, Q.pow_zero, Q.one_mul]
  rw [hu2, hu4, hu6] at hcross
  have h4eq : (Q.ofInt (4 : Nat)) = 4 := rfl
  have h3eq : (Q.ofInt (4 - 1 : Nat)) = 3 := rfl
  rw [h4eq, h3eq] at hcross
  have hpoly : 12 * (u * u) + (u * u) * (u * u) - 8 * (u * u) * (u * u) * (u * u) = 1 := by
    grind
  have hw_pos : 0 < u * u := Q.mul_pos hu0 hu0
  have hw_lt1 : u * u < 1 := by
    have h1 := Q.mul_lt_mul_of_pos_left hu1 hu0
    rw [Q.mul_one] at h1
    exact Q.lt_trans h1 hu1
  have hw_lt : u * u < (1 : Q) / 12 := by
    by_cases hlt : u * u < (1 : Q) / 12
    · exact hlt
    · have hge : (1 : Q) / 12 ≤ u * u := by rw [Q.lt_def] at hlt; rw [Q.le_def]; omega
      have h12w : 0 ≤ 12 * (u * u) - 1 := by
        have hm := Q.mul_le_mul_of_nonneg_left hge (by decide : (0 : Q) ≤ 12)
        have hl : (12 : Q) * ((1 : Q) / 12) = 1 := by decide
        rw [hl] at hm
        exact Q.sub_nonneg.mpr hm
      have h1mw2 : 0 < 1 - (u * u) * (u * u) := by
        have hsq : (u * u) * (u * u) < 1 := by
          have hm := Q.mul_lt_mul_of_pos_left hw_lt1 hw_pos
          rw [Q.mul_one] at hm
          exact Q.lt_trans hm hw_lt1
        exact Q.sub_pos.mpr hsq
      have h4w3 : 0 < 4 * (u * u) * (u * u) * (u * u) :=
        Q.mul_pos (Q.mul_pos (Q.mul_pos (by decide) hw_pos) hw_pos) hw_pos
      have hterm1 : 0 ≤ (12 * (u * u) - 1) * (1 - (u * u) * (u * u)) :=
        Q.mul_nonneg h12w (Q.le_of_lt h1mw2)
      have hsum_pos : 0 < (12 * (u * u) - 1) * (1 - (u * u) * (u * u)) +
          4 * (u * u) * (u * u) * (u * u) := by
        have hadd := Q.add_le_add_right hterm1 (4 * (u * u) * (u * u) * (u * u))
        rw [Q.zero_add] at hadd
        exact Q.lt_of_lt_of_le h4w3 hadd
      have hzero : (12 * (u * u) - 1) * (1 - (u * u) * (u * u)) +
          4 * (u * u) * (u * u) * (u * u) = 0 := by grind
      rw [hzero] at hsum_pos
      exact absurd hsum_pos (by decide)
  refine ⟨hw_lt, ?_⟩
  have hid := (donnay_Cp_admissibility_identity 4 1 u y (by omega) (by decide) hu0 hu1 hy hy2).mp hphi
  change 1 * u * m = (Q.ofInt (4 - 1 : Nat)) * y at hid
  rw [hid]
  have h3eq' : (Q.ofInt (4 - 1 : Nat)) = 3 := rfl
  rw [h3eq']
  have hu4_lt : u ^ 4 < (3 : Q) / 4 := by
    rw [hu4]
    have hsq := Q.mul_lt_mul_of_pos_left hw_lt hw_pos
    have hsq2 := Q.mul_lt_mul_of_pos_right hw_lt (by decide : (0 : Q) < 1 / 12)
    have htrans := Q.lt_trans hsq hsq2
    exact Q.lt_trans htrans (by decide : ((1 : Q) / 12) * ((1 : Q) / 12) < 3 / 4)
  have hy2_gt : (1 : Q) / 4 < y * y := by
    rw [hy2]
    have h1 := Q.add_lt_add_right (Q.neg_lt_neg hu4_lt) 1
    have hr : -((3 : Q) / 4) + 1 = 1 / 4 := by decide
    have hl : -(u ^ 4) + 1 = 1 - u ^ 4 := by grind
    rw [hr, hl] at h1; exact h1
  have hy_gt : (1 : Q) / 2 < y := by
    by_cases hgt : (1 : Q) / 2 < y
    · exact hgt
    · have hle : y ≤ (1 : Q) / 2 := by rw [Q.lt_def] at hgt; rw [Q.le_def]; omega
      have hsq : y * y ≤ (1 : Q) / 4 := by
        have hm1 := Q.mul_le_mul_of_nonneg_left hle (Q.le_of_lt hy)
        have hm2 := Q.mul_le_mul_of_nonneg_right hle (by decide : (0 : Q) ≤ 1 / 2)
        have htr := Q.le_trans hm1 hm2
        have hq : ((1 : Q) / 2) * ((1 : Q) / 2) = 1 / 4 := by decide
        rw [hq] at htr; exact htr
      exact absurd (Q.lt_of_lt_of_le hy2_gt hsq) (by decide)
  have h2y : 1 < 2 * y := by
    have hm := Q.mul_lt_mul_of_pos_left hy_gt (by decide : (0 : Q) < 2)
    have hl : (2 : Q) * ((1 : Q) / 2) = 1 := by decide
    rw [hl] at hm; exact hm
  have hadd := Q.add_lt_add_right h2y y
  have hr : 2 * y + y = 3 * y := by grind
  rw [hr] at hadd; exact hadd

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

/-- Non-vacuity witness for `qpDerivNum_pos` ($p = 2, s = 1/2$) and the $p = 8/5 < 5/3$
sign reversal (`qpDerivNum (8/5) 0 < 0`). -/
example : 0 < qpDerivNum 2 ((1 : Q) / 2) ∧ qpDerivNum ((8 : Q) / 5) 0 < 0 :=
  ⟨qpDerivNum_pos 2 ((1 : Q) / 2) (by decide) (by decide) (by decide), by decide⟩

/-- Non-vacuity witness for `donnay_Qp_admissibility_identity`: $p = 4, u = 5/6, a = 1$,
$y^{p-1} = 13/12, y = 11/39$ (verifying $a u m = y + \frac{2(p-2)}{p}\frac{u^2}{y^{p-1}}$). -/
example :
    let t := 2 * ((5 : Q) / 6) / (1 * 4 * ((13 : Q) / 12))
    let m := (1 - t * t) / (2 * t)
    1 * ((5 : Q) / 6) * m = ((11 : Q) / 39) + 2 * (4 - 2) * (((5 : Q) / 6) * ((5 : Q) / 6)) / (4 * ((13 : Q) / 12)) :=
  donnay_Qp_admissibility_identity 4 1 ((5 : Q) / 6) ((11 : Q) / 39) ((13 : Q) / 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `donnay_collapse_Cp_endpoints` & `phiCpDenom_pos`: $p = 3, a = 1$. -/
example : (phiCp 3 1 0 = 0 ∧ phiCp 3 1 1 = 4) ∧ 0 < phiCpDenom 3 1 ((1 : Q) / 2) :=
  ⟨donnay_collapse_Cp_endpoints 3 1 (by omega) (by decide),
   phiCpDenom_pos 3 1 ((1 : Q) / 2) (by omega) (by decide) (by decide) (by decide)⟩

end Billiards.Stadia
