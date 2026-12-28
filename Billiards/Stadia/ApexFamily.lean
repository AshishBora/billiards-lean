/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Stadia.Monodromy

/-!
# Part IV, Module 2: Infinite Apex-to-Apex Orbit Family $\mathcal{A}_k$ (`Billiards/Stadia/ApexFamily.lean`)

Formalizes **Theorem 2**: complete exact rational classification and strict nesting of the infinite
apex-to-apex family $\mathcal{A}_k$ ($k \ge 0$) in any symmetric convex stadium with cap half-width
$a > 0$, straight-wall half-length $h > 0$, and apex curvature $\kappa_0 > 0$:
- `apexHalfTrace`: $(-1)^k \operatorname{tr}(H_k) = 2 - \frac{4\kappa_0((h+a)^2 + k^2)}{h+a}$
- `apex_elliptic_iff`: exact linear ellipticity criterion $\kappa_0((h+a)^2 + k^2) < h + a$
- `apex_strict_nesting`: $\mathcal{E}_{k+1} \subseteq \mathcal{E}_k$
- `apex_strict_nesting_witness`: strictness $\mathcal{E}_0 \setminus \mathcal{E}_1 \ne \emptyset$ via $E(3/5, 1/2)$
- `apex_higher_period_necessary`: for $k \ge 1$, ellipticity implies $2 k \kappa_0 < 1$
- `apex_k0_oblate_iff`, `apex_k0_Cp_iff`, `apex_k0_Cp_circular`
-/

namespace Billiards.Stadia

open Billiards.NoSlip

/-- Exact signed half-period trace $(-1)^k \operatorname{tr}(H_k)$ of the $(2k+2)$-bounce
apex-to-apex orbit $\mathcal{A}_k$ after exact radical cancellation. -/
def apexHalfTrace (k0 a h : Q) (k : Nat) : Q :=
  2 - 4 * k0 * ((h + a) * (h + a) + (Q.ofInt k) * (Q.ofInt k)) / (h + a)

private theorem ofInt_nat_nonneg (k : Nat) : (0 : Q) ≤ Q.ofInt k := by
  rw [Q.nonneg_iff]; simp

private theorem ofInt_nat_pos {k : Nat} (hk : 1 ≤ k) : (0 : Q) < Q.ofInt k := by
  rw [Q.pos_iff]; simp; omega

private theorem ofInt_nat_lt_succ (k : Nat) : Q.ofInt k < Q.ofInt (k + 1 : Nat) := by
  rw [Q.lt_def]; simp; omega

/-- **Theorem 2(a):** Exact linear ellipticity criterion for $\mathcal{A}_k$:
$-2 < (-1)^k \operatorname{tr}(H_k) < 2 \iff \kappa_0((h+a)^2 + k^2) < h + a$. -/
theorem apex_elliptic_iff (k0 a h : Q) (k : Nat) (hk0 : 0 < k0) (hu : 0 < h + a) :
    (-2 < apexHalfTrace k0 a h k ∧ apexHalfTrace k0 a h k < 2) ↔
    k0 * ((h + a) * (h + a) + (Q.ofInt k) * (Q.ofInt k)) < h + a := by
  unfold apexHalfTrace
  let u := h + a
  let N := k0 * (u * u + (Q.ofInt k) * (Q.ofInt k))
  change (-2 < 2 - 4 * k0 * (u * u + (Q.ofInt k) * (Q.ofInt k)) / u ∧
    2 - 4 * k0 * (u * u + (Q.ofInt k) * (Q.ofInt k)) / u < 2) ↔ N < u
  have hu_ne : u ≠ 0 := Q.ne_of_gt hu
  have hN_pos : 0 < N := by
    have hu2 : 0 < u * u := Q.mul_pos hu hu
    have hk2 : 0 ≤ (Q.ofInt k) * (Q.ofInt k) := Q.sq_nonneg _
    have hsum : 0 < u * u + (Q.ofInt k) * (Q.ofInt k) := by
      have := Q.add_le_add_right hk2 (u * u)
      rw [Q.zero_add, Q.add_comm] at this
      exact Q.lt_of_lt_of_le hu2 this
    exact Q.mul_pos hk0 hsum
  have hterm : 4 * k0 * (u * u + (Q.ofInt k) * (Q.ofInt k)) / u = 4 * N / u := by
    simp only [N]; grind
  rw [hterm]
  constructor
  · rintro ⟨h1, _⟩
    have hsub : 4 * N / u < 4 := by
      have h1' := Q.add_lt_add_right h1 (4 * N / u + 2)
      have hl : (-2 : Q) + (4 * N / u + 2) = 4 * N / u := by grind
      have hr : (2 - 4 * N / u) + (4 * N / u + 2) = 4 := by grind
      rw [hl, hr] at h1'; exact h1'
    have hmul := Q.mul_lt_mul_of_pos_right hsub hu
    rw [Q.div_mul_cancel hu_ne] at hmul
    have h4pos : (0 : Q) < 4 := by decide
    have hdiv := Q.div_lt_div_of_pos_right hmul h4pos
    have hl : 4 * N / 4 = N := by grind
    have hr : 4 * u / 4 = u := by grind
    rw [hl, hr] at hdiv
    exact hdiv
  · intro hNu
    refine ⟨?_, ?_⟩
    · have h4pos : (0 : Q) < 4 := by decide
      have hmul : 4 * N < 4 * u := Q.mul_lt_mul_of_pos_left hNu h4pos
      have hdiv : 4 * N / u < 4 * u / u := Q.div_lt_div_of_pos_right hmul hu
      rw [Q.mul_div_cancel hu_ne] at hdiv
      have hneg := Q.neg_lt_neg hdiv
      have hadd := Q.add_lt_add_right hneg 2
      have hl : (-4 : Q) + 2 = -2 := by grind
      have hr : -(4 * N / u) + 2 = 2 - 4 * N / u := by grind
      rw [hl, hr] at hadd; exact hadd
    · have h4pos : (0 : Q) < 4 := by decide
      have hpos : 0 < 4 * N / u := Q.div_pos_of_pos (Q.mul_pos h4pos hN_pos) hu
      have hneg := Q.neg_lt_neg hpos
      have hadd := Q.add_lt_add_right hneg 2
      have hl : -(4 * N / u) + 2 = 2 - 4 * N / u := by grind
      have hr : -(0 : Q) + 2 = 2 := by grind
      rw [hl, hr] at hadd; exact hadd

/-- **Theorem 2(b) (Strict Nesting Inclusion):** If $\mathcal{A}_{k+1}$ exists ($h > k a$) and is
linearly elliptic, then $\mathcal{A}_k$ exists ($h > (k-1)a$ for $k \ge 1$ and $h > 0$) and is
linearly elliptic. -/
theorem apex_strict_nesting (k0 a h : Q) (k : Nat) (hk0 : 0 < k0) (ha : 0 < a)
    (h_exist : (Q.ofInt k) * a < h)
    (h_ell : k0 * ((h + a) * (h + a) +
      (Q.ofInt (k + 1 : Nat)) * (Q.ofInt (k + 1 : Nat))) < h + a) :
    ((Q.ofInt (k - 1 : Nat)) * a < h ∧ 0 < h) ∧
    k0 * ((h + a) * (h + a) + (Q.ofInt k) * (Q.ofInt k)) < h + a := by
  have hk_nonneg : (0 : Q) ≤ Q.ofInt k := ofInt_nat_nonneg k
  have hh_pos : 0 < h :=
    Q.lt_of_le_of_lt (Q.mul_nonneg hk_nonneg (Q.le_of_lt ha)) h_exist
  have hprev_exist : (Q.ofInt (k - 1 : Nat)) * a < h := by
    have hle : Q.ofInt (k - 1 : Nat) ≤ Q.ofInt k := by
      rw [Q.le_def]; simp
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_right hle (Q.le_of_lt ha)) h_exist
  have hk_lt : Q.ofInt k < Q.ofInt (k + 1 : Nat) := ofInt_nat_lt_succ k
  have hk2_lt : (Q.ofInt k) * (Q.ofInt k) < (Q.ofInt (k + 1 : Nat)) * (Q.ofInt (k + 1 : Nat)) := by
    have hdiff : (Q.ofInt (k + 1 : Nat)) * (Q.ofInt (k + 1 : Nat)) - (Q.ofInt k) * (Q.ofInt k) =
        (Q.ofInt (k + 1 : Nat) - Q.ofInt k) * (Q.ofInt (k + 1 : Nat) + Q.ofInt k) := by grind
    rw [← Q.sub_pos, hdiff]
    have h1 : 0 < Q.ofInt (k + 1 : Nat) - Q.ofInt k := Q.sub_pos.mpr hk_lt
    have h2 : 0 < Q.ofInt (k + 1 : Nat) + Q.ofInt k := by
      have hp1 : (0 : Q) < Q.ofInt (k + 1 : Nat) := ofInt_nat_pos (Nat.succ_pos k)
      have := Q.add_le_add_right hk_nonneg (Q.ofInt (k + 1 : Nat))
      rw [Q.zero_add, Q.add_comm] at this
      exact Q.lt_of_lt_of_le hp1 this
    exact Q.mul_pos h1 h2
  have hsum_lt : (h + a) * (h + a) + (Q.ofInt k) * (Q.ofInt k) <
      (h + a) * (h + a) + (Q.ofInt (k + 1 : Nat)) * (Q.ofInt (k + 1 : Nat)) := by
    have := Q.add_lt_add_right hk2_lt ((h + a) * (h + a))
    rw [Q.add_comm _ ((h + a) * (h + a)), Q.add_comm _ ((h + a) * (h + a))] at this
    exact this
  have hmul_lt := Q.mul_lt_mul_of_pos_left hsum_lt hk0
  exact ⟨⟨hprev_exist, hh_pos⟩, Q.lt_trans hmul_lt h_ell⟩

/-- **Theorem 2(b') (Strictness Witness):** The oblate elliptical stadium $E(3/5, 1/2)$ lies in
$\mathcal{E}_0 \setminus \mathcal{E}_1$: $\mathcal{A}_0$ is linearly elliptic while $\mathcal{A}_1$
is strictly hyperbolic ($-\operatorname{tr}(H_1) < -2$). -/
theorem apex_strict_nesting_witness :
    let a : Q := (3 : Q) / 5
    let h : Q := (1 : Q) / 2
    (-2 < apexHalfTrace a a h 0 ∧ apexHalfTrace a a h 0 < 2) ∧
    apexHalfTrace a a h 1 < -2 := by
  decide

/-- **Theorem 2(c) (Higher-Period Discriminant Bound):** For any $k \ge 1$, linear ellipticity of
$\mathcal{A}_k$ requires $2 k \kappa_0 < 1$. -/
theorem apex_higher_period_necessary (k0 a h : Q) (k : Nat) (_hk : 1 ≤ k)
    (hk0 : 0 < k0) (hu : 0 < h + a)
    (h_ell : k0 * ((h + a) * (h + a) + (Q.ofInt k) * (Q.ofInt k)) < h + a) :
    2 * (Q.ofInt k) * k0 < 1 := by
  let u := h + a
  change k0 * (u * u + (Q.ofInt k) * (Q.ofInt k)) < u at h_ell
  have hsq : 0 ≤ (u - Q.ofInt k) * (u - Q.ofInt k) := Q.sq_nonneg _
  have hamgm : 2 * u * Q.ofInt k ≤ u * u + (Q.ofInt k) * (Q.ofInt k) := by
    rw [← Q.sub_nonneg]
    have heq : (u * u + (Q.ofInt k) * (Q.ofInt k)) - 2 * u * Q.ofInt k =
        (u - Q.ofInt k) * (u - Q.ofInt k) := by grind
    rw [heq]; exact hsq
  have hmul : k0 * (2 * u * Q.ofInt k) < u :=
    Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hamgm (Q.le_of_lt hk0)) h_ell
  have hdiv := Q.div_lt_div_of_pos_right hmul hu
  have hu_ne : u ≠ 0 := Q.ne_of_gt hu
  have hl : k0 * (2 * u * Q.ofInt k) / u = 2 * (Q.ofInt k) * k0 := by grind
  have hr : u / u = 1 := Q.div_self hu_ne
  rw [hl, hr] at hdiv
  exact hdiv

/-- **Theorem 2(d) (Oblate Elliptical Stadia $E(a, h)$):** For $a > 0, h > 0$, the horizontal
2-bounce orbit $\mathcal{A}_0$ is linearly elliptic iff $h < 1/a - a$. -/
theorem apex_k0_oblate_iff (a h : Q) (ha : 0 < a) (hh : 0 < h) :
    (-2 < apexHalfTrace a a h 0 ∧ apexHalfTrace a a h 0 < 2) ↔ h < 1 / a - a := by
  have hu : 0 < h + a := Q.add_pos hh ha
  rw [apex_elliptic_iff a a h 0 ha hu]
  have h0 : (Q.ofInt (0 : Nat)) = 0 := rfl
  rw [h0, Q.zero_mul, Q.add_zero]
  have ha_ne : a ≠ 0 := Q.ne_of_gt ha
  have hu_ne : h + a ≠ 0 := Q.ne_of_gt hu
  constructor
  · intro hlt
    have h1 := Q.div_lt_div_of_pos_right hlt hu
    have hl : a * ((h + a) * (h + a)) / (h + a) = a * (h + a) := by grind
    have hr : (h + a) / (h + a) = 1 := Q.div_self hu_ne
    rw [hl, hr] at h1
    have h2 := Q.div_lt_div_of_pos_right h1 ha
    have hl2 : a * (h + a) / a = h + a := by grind
    rw [hl2] at h2
    have h3 := Q.add_lt_add_right h2 (-a)
    have hl3 : h + a + -a = h := by grind
    have hr3 : 1 / a + -a = 1 / a - a := rfl
    rw [hl3, hr3] at h3; exact h3
  · intro hlt
    have h1 := Q.add_lt_add_right hlt a
    have hr1 : (1 / a - a) + a = 1 / a := by grind
    rw [hr1] at h1
    have h2 := Q.mul_lt_mul_of_pos_left h1 ha
    have hr2 : a * (1 / a) = 1 := by grind
    rw [hr2] at h2
    have h3 := Q.mul_lt_mul_of_pos_right h2 hu
    have hl3 : a * (h + a) * (h + a) = a * ((h + a) * (h + a)) := by grind
    rw [hl3, Q.one_mul] at h3; exact h3

/-- **Theorem 2(e) ($C^2$ Algebraic Stadia $C_p(a, h)$):** For $p \ge 1, a > 0, h > 0$, the
horizontal 2-bounce orbit $\mathcal{A}_0$ ($\kappa_0 = 2a/p$) is linearly elliptic iff
$h < p/(2a) - a$. -/
theorem apex_k0_Cp_iff (p : Nat) (a h : Q) (hp : 1 ≤ p) (ha : 0 < a) (hh : 0 < h) :
    (-2 < apexHalfTrace (2 * a / Q.ofInt p) a h 0 ∧
     apexHalfTrace (2 * a / Q.ofInt p) a h 0 < 2) ↔
    h < (Q.ofInt p) / (2 * a) - a := by
  have hp_pos : (0 : Q) < Q.ofInt p := ofInt_nat_pos hp
  have h2a_pos : 0 < 2 * a := Q.mul_pos (by decide) ha
  have hk0 : 0 < 2 * a / Q.ofInt p := Q.div_pos_of_pos h2a_pos hp_pos
  have hu : 0 < h + a := Q.add_pos hh ha
  rw [apex_elliptic_iff (2 * a / Q.ofInt p) a h 0 hk0 hu]
  have h0 : (Q.ofInt (0 : Nat)) = 0 := rfl
  rw [h0, Q.zero_mul, Q.add_zero]
  have hp_ne : Q.ofInt p ≠ 0 := Q.ne_of_gt hp_pos
  have h2a_ne : 2 * a ≠ 0 := Q.ne_of_gt h2a_pos
  have hu_ne : h + a ≠ 0 := Q.ne_of_gt hu
  constructor
  · intro hlt
    have h1 := Q.div_lt_div_of_pos_right hlt hu
    have hl : (2 * a / Q.ofInt p) * ((h + a) * (h + a)) / (h + a) =
        (2 * a / Q.ofInt p) * (h + a) := by grind
    have hr : (h + a) / (h + a) = 1 := Q.div_self hu_ne
    rw [hl, hr] at h1
    have h2 := Q.mul_lt_mul_of_pos_left h1 hp_pos
    have hl2 : Q.ofInt p * ((2 * a / Q.ofInt p) * (h + a)) = (2 * a) * (h + a) := by grind
    rw [hl2, Q.mul_one] at h2
    have h3 := Q.div_lt_div_of_pos_right h2 h2a_pos
    have hl3 : 2 * a * (h + a) / (2 * a) = h + a := by grind
    rw [hl3] at h3
    have h4 := Q.add_lt_add_right h3 (-a)
    have hl4 : h + a + -a = h := by grind
    have hr4 : Q.ofInt p / (2 * a) + -a = Q.ofInt p / (2 * a) - a := rfl
    rw [hl4, hr4] at h4; exact h4
  · intro hlt
    have h1 := Q.add_lt_add_right hlt a
    have hr1 : (Q.ofInt p / (2 * a) - a) + a = Q.ofInt p / (2 * a) := by grind
    rw [hr1] at h1
    have h2 := Q.mul_lt_mul_of_pos_left h1 h2a_pos
    have hr2 : 2 * a * (Q.ofInt p / (2 * a)) = Q.ofInt p := by grind
    rw [hr2] at h2
    have h3 := Q.div_lt_div_of_pos_right h2 hp_pos
    have hl3 : 2 * a * (h + a) / Q.ofInt p = (2 * a / Q.ofInt p) * (h + a) := by grind
    rw [hl3, Q.div_self hp_ne] at h3
    have h4 := Q.mul_lt_mul_of_pos_right h3 hu
    have hl4 : (2 * a / Q.ofInt p) * (h + a) * (h + a) =
        (2 * a / Q.ofInt p) * ((h + a) * (h + a)) := by grind
    rw [hl4, Q.one_mul] at h4; exact h4

/-- **Theorem 2(f) ($C^2$ Circular-Aspect Stadia $C_p(1, h)$, $p \ge 3$):** Smoothing the circular
Bunimovich stadium at $a = 1$ creates an elliptic horizontal 2-bounce window $0 < h < p/2 - 1$. -/
theorem apex_k0_Cp_circular (p : Nat) (h : Q) (hp : 3 ≤ p) (hh : 0 < h) :
    (-2 < apexHalfTrace (2 / Q.ofInt p) 1 h 0 ∧
     apexHalfTrace (2 / Q.ofInt p) 1 h 0 < 2) ↔
    h < (Q.ofInt p) / 2 - 1 := by
  have h1 := apex_k0_Cp_iff p 1 h (by omega) (by decide) hh
  have h21 : (2 : Q) * 1 = 2 := by decide
  rw [h21] at h1
  exact h1

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `apex_k0_oblate_iff`: Oblate $E(3/5, 1/2)$ ($k = 0$). -/
example :
    -2 < apexHalfTrace ((3 : Q) / 5) ((3 : Q) / 5) ((1 : Q) / 2) 0 ∧
    apexHalfTrace ((3 : Q) / 5) ((3 : Q) / 5) ((1 : Q) / 2) 0 < 2 := by
  exact (apex_k0_oblate_iff ((3 : Q) / 5) ((1 : Q) / 2) (by decide) (by decide)).mpr (by decide)

/-- Non-vacuity witness for `apex_elliptic_iff`, `apex_strict_nesting`, and
`apex_higher_period_necessary`: Oblate $E(1/3, 1/2)$ ($k = 1$, diamond 4-bounce). -/
example :
    (-2 < apexHalfTrace ((1 : Q) / 3) ((1 : Q) / 3) ((1 : Q) / 2) 1 ∧
     apexHalfTrace ((1 : Q) / 3) ((1 : Q) / 3) ((1 : Q) / 2) 1 < 2) ∧
    2 * (Q.ofInt 1) * ((1 : Q) / 3) < 1 := by
  have h_ell : ((1 : Q) / 3) * ((((1 : Q) / 2) + ((1 : Q) / 3)) * (((1 : Q) / 2) + ((1 : Q) / 3)) +
      (Q.ofInt 1) * (Q.ofInt 1)) < ((1 : Q) / 2) + ((1 : Q) / 3) := by decide
  refine ⟨(apex_elliptic_iff ((1 : Q) / 3) ((1 : Q) / 3) ((1 : Q) / 2) 1
      (by decide) (by decide)).mpr h_ell,
    apex_higher_period_necessary ((1 : Q) / 3) ((1 : Q) / 3) ((1 : Q) / 2) 1
      (by omega) (by decide) (by decide) h_ell⟩

/-- Non-vacuity witness for `apex_strict_nesting` at $k = 0$ on $E(1/3, 1/2)$. -/
example :
    ((Q.ofInt (0 - 1 : Nat)) * ((1 : Q) / 3) < ((1 : Q) / 2) ∧ (0 : Q) < (1 : Q) / 2) ∧
    ((1 : Q) / 3) * ((((1 : Q) / 2) + ((1 : Q) / 3)) * (((1 : Q) / 2) + ((1 : Q) / 3)) +
      (Q.ofInt (0 : Nat)) * (Q.ofInt (0 : Nat))) < ((1 : Q) / 2) + ((1 : Q) / 3) := by
  exact apex_strict_nesting ((1 : Q) / 3) ((1 : Q) / 3) ((1 : Q) / 2) 0
    (by decide) (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `apex_k0_Cp_circular`: Circular-aspect $C_4(1, 1/2)$ ($k = 0$). -/
example :
    -2 < apexHalfTrace (2 / Q.ofInt 4) 1 ((1 : Q) / 2) 0 ∧
    apexHalfTrace (2 / Q.ofInt 4) 1 ((1 : Q) / 2) 0 < 2 := by
  exact (apex_k0_Cp_circular 4 ((1 : Q) / 2) (by omega) (by decide)).mpr (by decide)

end Billiards.Stadia
