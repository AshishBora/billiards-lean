/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Stadia.Monodromy

/-!
# Part V, Module 4: Certified Macroscopic Wojtkowski Defocusing Cones (`Billiards/SmoothOvals/WojtkowskiCones.lean`)

Formalizes **Theorem 5 (Q2-B: Certified Macroscopic Wojtkowski Defocusing Cones on $E_2(1)$)**
in pure zero-sqrt rational arithmetic over `Q`, reusing `Billiards.Stadia.Mat2Q`:
1. **Exact Rational Wojtkowski Cone Invariance & Uniform Expansion (`wojtkowski_cone_invariance`):**
   Using the exact wavefront step matrix `wojtStepMat c1 L = F(L) * R(c1)` from `Monodromy.lean`,
   whenever $L \ge 2/c_1 + 2/c_2 + \delta$, the cone $\mathcal{W}(c_1, \delta)$ maps strictly into
   $\mathcal{W}(c_2, \delta)$ with uniform per-bounce expansion $d\theta' \ge (1 + c_1 \delta) d\theta$.
2. **Zero-Sqrt 4-Cap Curvature Certification on $E_2(1)$ (`E2_cap_curvature_lower_bound`):**
   On each polar cap $u \le 1/64$ ($|x| \le 1/8$) of $E_2(1) : x^2 + y^2 + 2 x^2 y^2 = 1$,
   certifies $v \ge 21/22 > (19/20)^2$ and the square-free curvature-squared lower bound
   $\kappa^2 > (14848 / 8019)^2 > (9/5)^2$ (hence $c = 2\kappa / \cos\phi \ge 18/5$).
3. **Zero-Sqrt 4-Cap Chord Certification (`E2_cap_chord_lower_bounds`):**
   Certifies $L_{\text{opp}}^2 \ge (19/10)^2$ for opposite caps and $L_{\text{adj}}^2 > (23/20)^2$
   for adjacent caps across all four caps.
4. **Complete $K_4$ Cap-Transition Certification (`E2_K4_cone_certified`):**
   Certifies uniform per-bounce expansion $\ge 96/25 = 3.84$ on opposite-cap transitions
   ($\delta_{\text{opp}} = 71/90$) and $\ge 57/50 = 1.14$ across the entire complete $K_4$
   cap-transition graph ($\delta_{\text{all}} = 7/180$)!
-/

namespace Billiards.SmoothOvals

open Billiards.NoSlip
open Billiards.Stadia

/-- Wavefront defocusing cone $\mathcal{W}(c, \delta) = \{(dq, d\theta) : d\theta > 0 \land (2/c + \delta) d\theta \le dq\}$. -/
def inWojtCone (c δ dq dθ : Q) : Prop :=
  0 < dθ ∧ (2 / c + δ) * dθ ≤ dq

/-- One bounce-plus-flight wavefront step $F(L) R(c_1) = \begin{pmatrix} c_1 L - 1 & -L \\ c_1 & -1 \end{pmatrix}$. -/
def wojtStepMat (c1 L : Q) : Mat2Q :=
  (Mat2Q.flightMat L).mul (Mat2Q.reflMat c1)

/-- Action of a `Mat2Q` matrix on a 2D rational wavefront vector `(dq, dθ)`. -/
def applyMat2Q (M : Mat2Q) (v : Q × Q) : Q × Q :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- Explicit coordinate formula for `applyMat2Q (wojtStepMat c1 L) (dq, dθ)`. -/
theorem wojtStepMat_apply (c1 L dq dθ : Q) :
    applyMat2Q (wojtStepMat c1 L) (dq, dθ) = ((c1 * L - 1) * dq - L * dθ, c1 * dq - dθ) := by
  unfold applyMat2Q wojtStepMat Mat2Q.flightMat Mat2Q.reflMat Mat2Q.mul
  simp only [Prod.mk.injEq]
  constructor <;> grind

/-- **Theorem 5(a) (Exact Rational Wojtkowski Cone Invariance & Uniform Expansion Lemma):**
For $c_1, c_2, L, \delta > 0$ satisfying $2/c_1 + 2/c_2 + \delta \le L$ and any $(dq, d\theta)$
in $\mathcal{W}(c_1, \delta)$, the post-flight wavefront vector
`(dq', dθ') = applyMat2Q (wojtStepMat c1 L) (dq, dθ)` satisfies:
1. Strict cone invariance: `inWojtCone c2 δ dq' dθ'`,
2. Uniform per-bounce expansion: `(1 + c1 * δ) * dθ ≤ dθ'`. -/
theorem wojtkowski_cone_invariance (c1 c2 L δ dq dθ : Q)
    (hc1 : 0 < c1) (_hc2 : 0 < c2) (hδ : 0 < δ)
    (hdef : 2 / c1 + 2 / c2 + δ ≤ L) (hin : inWojtCone c1 δ dq dθ) :
    let v' := applyMat2Q (wojtStepMat c1 L) (dq, dθ)
    inWojtCone c2 δ v'.1 v'.2 ∧ (1 + c1 * δ) * dθ ≤ v'.2 := by
  intro v'
  have hv' : v' = ((c1 * L - 1) * dq - L * dθ, c1 * dq - dθ) := wojtStepMat_apply c1 L dq dθ
  have hv1 : v'.1 = (c1 * L - 1) * dq - L * dθ := congrArg Prod.fst hv'
  have hv2 : v'.2 = c1 * dq - dθ := congrArg Prod.snd hv'
  rcases hin with ⟨hdθ, hcone⟩
  have hc1_ne : c1 ≠ 0 := Q.ne_of_gt hc1
  -- Step 1: Uniform expansion dθ' ≥ (1 + c1 * δ) * dθ
  have hexp : (1 + c1 * δ) * dθ ≤ v'.2 := by
    rw [hv2]
    have h1 := Q.mul_le_mul_of_nonneg_left hcone (Q.le_of_lt hc1)
    have h2 := Q.add_le_add_right h1 (-dθ)
    have hl : c1 * ((2 / c1 + δ) * dθ) + -dθ = (1 + c1 * δ) * dθ := by grind
    have hr : c1 * dq + -dθ = c1 * dq - dθ := by grind
    rw [hl, hr] at h2; exact h2
  have hdθ'_pos : 0 < v'.2 := by
    have hfac : 0 < 1 + c1 * δ := by
      have h := Q.add_lt_add_right (Q.mul_pos hc1 hδ) 1
      rw [Q.zero_add, Q.add_comm] at h
      exact Q.lt_trans (by decide) h
    exact Q.lt_of_lt_of_le (Q.mul_pos hfac hdθ) hexp
  -- Step 2: Cone invariance (2/c2 + δ) * dθ' ≤ dq'
  have hinv : (2 / c2 + δ) * v'.2 ≤ v'.1 := by
    have hL_ge : 2 / c1 ≤ L - (2 / c2 + δ) := by
      have h := Q.sub_nonneg.mpr hdef
      have heq : L - (2 / c1 + 2 / c2 + δ) = L - (2 / c2 + δ) - 2 / c1 := by grind
      rw [heq] at h; exact Q.sub_nonneg.mp h
    have h1 := Q.mul_le_mul_of_nonneg_right hL_ge (Q.le_of_lt hdθ'_pos)
    have h2 : dq ≤ (2 / c1) * v'.2 := by
      rw [hv2]
      have hdiff : (2 / c1) * (c1 * dq - dθ) - dq = dq - (2 / c1) * dθ := by grind
      have hge : 0 ≤ dq - (2 / c1) * dθ := by
        have hsub := Q.sub_nonneg.mpr hcone
        have hδdθ : 0 ≤ δ * dθ := Q.le_of_lt (Q.mul_pos hδ hdθ)
        have hsum := Q.add_nonneg hsub hδdθ
        have heq : dq - (2 / c1 + δ) * dθ + δ * dθ = dq - (2 / c1) * dθ := by grind
        rw [heq] at hsum; exact hsum
      exact Q.sub_nonneg.mp (hdiff.symm ▸ hge)
    have h3 : dq ≤ (L - (2 / c2 + δ)) * v'.2 := Q.le_trans h2 h1
    have hsub := Q.sub_nonneg.mpr h3
    have heq : (L - (2 / c2 + δ)) * v'.2 - dq = v'.1 - (2 / c2 + δ) * v'.2 := by
      rw [hv1, hv2]; grind
    rw [heq] at hsub
    exact Q.sub_nonneg.mp hsub
  exact ⟨⟨hdθ'_pos, hinv⟩, hexp⟩

/-- Denominator base $D(u, v) = u (1 + 2 v)^2 + v (1 + 2 u)^2$ for the curvature of $E_2(1)$. -/
def D_E2 (u v : Q) : Q :=
  u * ((1 + 2 * v) * (1 + 2 * v)) + v * ((1 + 2 * u) * (1 + 2 * u))

/-- Curvature numerator $N(u, v) = (1 + 2 u)(1 + 2 v)(1 - 6 u v)$ of $E_2(1)$. -/
def N_E2 (u v : Q) : Q :=
  (1 + 2 * u) * (1 + 2 * v) * (1 - 6 * u * v)

/-- **Theorem 5(b) (Zero-Sqrt Polar-Cap Curvature Lower Bound on $E_2(1)$):**
For every boundary point $(u, v)$ on $E_2(1)$ ($u + v + 2 u v = 1$) in the macroscopic polar cap
$0 \le u \le 1/64$ ($|x| \le 1/8$):
1. $21/22 \le v \le 1$ (in particular $(19/20)^2 < v$),
2. $29/11 \le N_{E_2}(u, v)$ and $0 < D_{E_2}(u, v) \le 1233/1024 < (9/8)^2$,
3. Exact square-free curvature-squared bounds:
   `(14848 / 8019)^2 * D^3 < N^2` and `(9 / 5)^2 * D^3 < N^2` (hence $\kappa > 14848/8019 > 9/5$!). -/
theorem E2_cap_curvature_lower_bound (u v : Q)
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 64) (hcurve : u + v + 2 * u * v = 1) :
    (21 / 22 : Q) ≤ v ∧ v ≤ 1 ∧
    (14848 / 8019 : Q) * (14848 / 8019) * (D_E2 u v * D_E2 u v * D_E2 u v) <
      N_E2 u v * N_E2 u v ∧
    (9 / 5 : Q) * (9 / 5) * (D_E2 u v * D_E2 u v * D_E2 u v) <
      N_E2 u v * N_E2 u v := by
  have h1p2u_ge1 : 1 ≤ 1 + 2 * u := by
    have h := Q.add_le_add_right (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) hu0) 1
    rw [Q.zero_add, Q.add_comm] at h; exact h
  have h1p2u_pos : 0 < 1 + 2 * u := Q.lt_of_lt_of_le (by decide) h1p2u_ge1
  have h1p2u_ne : 1 + 2 * u ≠ 0 := Q.ne_of_gt h1p2u_pos
  have hv_eq : v = (1 - u) / (1 + 2 * u) := by grind
  -- 1. 21/22 ≤ v ≤ 1
  have hv_lb : (21 / 22 : Q) ≤ v := by
    rw [hv_eq]
    have hnum : (21 / 22 : Q) * (1 + 2 * u) ≤ 1 - u := by
      have h64 : 64 * u ≤ 1 := by
        have h := Q.mul_le_mul_of_nonneg_left hu (by decide : (0 : Q) ≤ 64)
        have hr : (64 : Q) * (1 / 64) = 1 := by decide
        rw [hr] at h; exact h
      have hsub := Q.sub_nonneg.mpr h64
      have hdiv := Q.mul_nonneg hsub (by decide : (0 : Q) ≤ 1 / 22)
      have heq : (1 - 64 * u) * (1 / 22) = (1 - u) - (21 / 22) * (1 + 2 * u) := by grind
      rw [heq] at hdiv; exact Q.sub_nonneg.mp hdiv
    have h := Q.div_le_div_of_pos_right hnum h1p2u_pos
    have hl : (21 / 22) * (1 + 2 * u) / (1 + 2 * u) = 21 / 22 := by grind
    rw [hl] at h; exact h
  have hv_ub : v ≤ 1 := by
    rw [hv_eq]
    have hnum : 1 - u ≤ 1 + 2 * u := by
      have h := Q.mul_nonneg (by decide : (0 : Q) ≤ 3) hu0
      have heq : 3 * u = (1 + 2 * u) - (1 - u) := by grind
      rw [heq] at h; exact Q.sub_nonneg.mp h
    have h := Q.div_le_div_of_pos_right hnum h1p2u_pos
    rw [Q.div_self h1p2u_ne] at h; exact h
  have hv_pos : 0 < v := Q.lt_of_lt_of_le (by decide) hv_lb
  -- 2. Numerator lower bound: 29/11 ≤ N_E2 u v
  have h1p2v_ge : (32 / 11 : Q) ≤ 1 + 2 * v := by
    have h := Q.add_le_add_right (Q.mul_le_mul_of_nonneg_left hv_lb (by decide : (0 : Q) ≤ 2)) 1
    have hl : 2 * (21 / 22 : Q) + 1 = 32 / 11 := by decide
    have hr : 2 * v + 1 = 1 + 2 * v := by grind
    rw [hl, hr] at h; exact h
  have huv_ub : u * v ≤ 1 / 64 := by
    have h1 := Q.mul_le_mul_of_nonneg_left hv_ub hu0
    rw [Q.mul_one] at h1
    exact Q.le_trans h1 hu
  have h1m6_ge : (29 / 32 : Q) ≤ 1 - 6 * u * v := by
    have h1 := Q.mul_le_mul_of_nonneg_left huv_ub (by decide : (0 : Q) ≤ 6)
    have h2 := Q.neg_le_neg h1
    have h3 := Q.add_le_add_right h2 1
    have hl : -(6 * (1 / 64 : Q)) + 1 = 29 / 32 := by decide
    have hr : -(6 * (u * v)) + 1 = 1 - 6 * u * v := by grind
    rw [hl, hr] at h3; exact h3
  have hN_lb : (29 / 11 : Q) ≤ N_E2 u v := by
    unfold N_E2
    have hp1 : (32 / 11 : Q) ≤ (1 + 2 * u) * (1 + 2 * v) := by
      have h1 := Q.mul_le_mul_of_nonneg_left h1p2v_ge (Q.le_of_lt h1p2u_pos)
      have h2 := Q.mul_le_mul_of_nonneg_right h1p2u_ge1 (by decide : (0 : Q) ≤ 32 / 11)
      rw [Q.one_mul] at h2
      exact Q.le_trans h2 h1
    have h3 := Q.mul_le_mul_of_nonneg_left h1m6_ge
      (Q.le_trans (by decide : (0 : Q) ≤ 32 / 11) hp1)
    have h4 := Q.mul_le_mul_of_nonneg_right hp1 (by decide : (0 : Q) ≤ 29 / 32)
    have hprod : (32 / 11 : Q) * (29 / 32) = 29 / 11 := by decide
    rw [hprod] at h4
    exact Q.le_trans h4 h3
  -- 3. Denominator base upper bound: 0 ≤ D_E2 u v ≤ 1233/1024 < (9/8)^2
  have h1p2v_ub : 1 + 2 * v ≤ 3 := by
    have h := Q.add_le_add_right (Q.mul_le_mul_of_nonneg_left hv_ub (by decide : (0 : Q) ≤ 2)) 1
    have hl : 2 * v + 1 = 1 + 2 * v := by grind
    have hr : 2 * (1 : Q) + 1 = 3 := by decide
    rw [hl, hr] at h; exact h
  have h1p2u_ub : 1 + 2 * u ≤ 33 / 32 := by
    have h := Q.add_le_add_right (Q.mul_le_mul_of_nonneg_left hu (by decide : (0 : Q) ≤ 2)) 1
    have hl : 2 * u + 1 = 1 + 2 * u := by grind
    have hr : 2 * (1 / 64 : Q) + 1 = 33 / 32 := by decide
    rw [hl, hr] at h; exact h
  have hD_nn : 0 ≤ D_E2 u v := by
    unfold D_E2
    exact Q.add_nonneg (Q.mul_nonneg hu0 (Q.sq_nonneg _))
      (Q.mul_nonneg (Q.le_of_lt hv_pos) (Q.sq_nonneg _))
  have hD_lt : D_E2 u v < 81 / 64 := by
    unfold D_E2
    have ht1 : u * ((1 + 2 * v) * (1 + 2 * v)) ≤ 9 / 64 := by
      have hsq : (1 + 2 * v) * (1 + 2 * v) ≤ 9 := by
        have hnn : 0 ≤ 1 + 2 * v := Q.le_trans (by decide) h1p2v_ge
        have h1 := Q.mul_le_mul_of_nonneg_left h1p2v_ub hnn
        have h2 := Q.mul_le_mul_of_nonneg_right h1p2v_ub (by decide : (0 : Q) ≤ 3)
        have h9 : (3 : Q) * 3 = 9 := by decide
        rw [h9] at h2; exact Q.le_trans h1 h2
      have h1 := Q.mul_le_mul_of_nonneg_left hsq hu0
      have h2 := Q.mul_le_mul_of_nonneg_right hu (by decide : (0 : Q) ≤ 9)
      have hr : (1 / 64 : Q) * 9 = 9 / 64 := by decide
      rw [hr] at h2; exact Q.le_trans h1 h2
    have ht2 : v * ((1 + 2 * u) * (1 + 2 * u)) ≤ 1089 / 1024 := by
      have hsq : (1 + 2 * u) * (1 + 2 * u) ≤ 1089 / 1024 := by
        have h1 := Q.mul_le_mul_of_nonneg_left h1p2u_ub (Q.le_of_lt h1p2u_pos)
        have h2 := Q.mul_le_mul_of_nonneg_right h1p2u_ub (by decide : (0 : Q) ≤ 33 / 32)
        have hr : (33 / 32 : Q) * (33 / 32) = 1089 / 1024 := by decide
        rw [hr] at h2; exact Q.le_trans h1 h2
      have h1 := Q.mul_le_mul_of_nonneg_left hsq (Q.le_of_lt hv_pos)
      have h2 := Q.mul_le_mul_of_nonneg_right hv_ub (by decide : (0 : Q) ≤ 1089 / 1024)
      rw [Q.one_mul] at h2; exact Q.le_trans h1 h2
    have hsum : u * ((1 + 2 * v) * (1 + 2 * v)) + v * ((1 + 2 * u) * (1 + 2 * u)) ≤
        1233 / 1024 := by
      have h1 := Q.add_le_add_right ht1 (v * ((1 + 2 * u) * (1 + 2 * u)))
      have h2 := Q.add_le_add_right ht2 (9 / 64)
      rw [Q.add_comm (v * _)] at h2
      have h3 := Q.le_trans h1 h2
      have hr : (1089 / 1024 : Q) + 9 / 64 = 1233 / 1024 := by decide
      rw [hr] at h3; exact h3
    exact Q.lt_of_le_of_lt hsum (by decide)
  -- 4. Cube D and square N
  have hD3_lt : D_E2 u v * D_E2 u v * D_E2 u v < (729 / 512 : Q) * (729 / 512) := by
    have hD2_lt : D_E2 u v * D_E2 u v < (81 / 64 : Q) * (81 / 64) := by
      have h1 := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hD_lt) hD_nn
      have h2 := Q.mul_lt_mul_of_pos_right hD_lt (by decide : (0 : Q) < 81 / 64)
      exact Q.lt_of_le_of_lt h1 h2
    have h1 := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hD_lt) (Q.mul_nonneg hD_nn hD_nn)
    have h2 := Q.mul_lt_mul_of_pos_right hD2_lt (by decide : (0 : Q) < 81 / 64)
    have h3 := Q.lt_of_le_of_lt h1 h2
    have hr : (81 / 64 : Q) * (81 / 64) * (81 / 64) = (729 / 512) * (729 / 512) := by decide
    rw [hr] at h3; exact h3
  have hN2_ge : (29 / 11 : Q) * (29 / 11) ≤ N_E2 u v * N_E2 u v := by
    have h1 := Q.mul_le_mul_of_nonneg_left hN_lb (by decide : (0 : Q) ≤ 29 / 11)
    have h2 := Q.mul_le_mul_of_nonneg_right hN_lb
      (Q.le_trans (by decide : (0 : Q) ≤ 29 / 11) hN_lb)
    exact Q.le_trans h1 h2
  have hsharp :
      (14848 / 8019 : Q) * (14848 / 8019) * (D_E2 u v * D_E2 u v * D_E2 u v) <
        N_E2 u v * N_E2 u v := by
    have h1 := Q.mul_lt_mul_of_pos_left hD3_lt
      (by decide : (0 : Q) < (14848 / 8019) * (14848 / 8019))
    have hconst : (14848 / 8019 : Q) * (14848 / 8019) * ((729 / 512) * (729 / 512)) =
        (29 / 11) * (29 / 11) := by decide
    rw [hconst] at h1
    exact Q.lt_of_lt_of_le h1 hN2_ge
  have h95 :
      (9 / 5 : Q) * (9 / 5) * (D_E2 u v * D_E2 u v * D_E2 u v) <
        N_E2 u v * N_E2 u v := by
    have hle := Q.mul_le_mul_of_nonneg_right
      (by decide : (9 / 5 : Q) * (9 / 5) ≤ (14848 / 8019) * (14848 / 8019))
      (Q.mul_nonneg (Q.mul_nonneg hD_nn hD_nn) hD_nn)
    exact Q.lt_of_le_of_lt hle hsharp
  exact ⟨hv_lb, hv_ub, hsharp, h95⟩

/-- Helper: if $0 \le a$, $0 \le b$, and $a^2 \le b^2$, then $a \le b$. -/
private theorem le_of_sq_le_sq {a b : Q} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by rw [Q.le_def] at hle; rw [Q.lt_def]; omega
    have h1 := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hlt) hb
    have h2 := Q.mul_lt_mul_of_pos_right hlt (Q.lt_of_le_of_lt hb hlt)
    exact Q.ne_of_lt (Q.lt_of_le_of_lt h (Q.lt_of_le_of_lt h1 h2)) rfl

/-- **Theorem 5(c) (Zero-Sqrt 4-Cap Chord Lower Bounds on $E_2(1)$):**
1. **Opposite caps ($C_N \leftrightarrow C_S$):** For any $(x_1, y_1) \in C_N$ ($x_1^2 \le 1/64, y_1 \ge 0$)
   and $(x_2, y_2) \in C_S$ ($x_2^2 \le 1/64, y_2 \le 0$) on $E_2(1)$,
   `(19 / 10)^2 ≤ (x1 - x2)^2 + (y1 - y2)^2`.
2. **Adjacent caps ($C_N \leftrightarrow C_E$):** For any $(x_1, y_1) \in C_N$ ($|x_1| \le 1/8, y_1 \ge 0$)
   and $(x_2, y_2) \in C_E$ ($x_2 \ge 0, |y_2| \le 1/8$) on $E_2(1)$,
   `(23 / 20)^2 < (x2 - x1)^2 + (y1 - y2)^2`. -/
theorem E2_cap_chord_lower_bounds (x1 y1 x2 y2 : Q)
    (h1 : x1 * x1 + y1 * y1 + 2 * (x1 * x1) * (y1 * y1) = 1)
    (h2 : x2 * x2 + y2 * y2 + 2 * (x2 * x2) * (y2 * y2) = 1) :
    ((x1 * x1 ≤ 1 / 64 ∧ 0 ≤ y1 ∧ x2 * x2 ≤ 1 / 64 ∧ y2 ≤ 0) →
      (19 / 10 : Q) * (19 / 10) ≤ (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) ∧
    ((-1 / 8 ≤ x1 ∧ x1 ≤ 1 / 8 ∧ 0 ≤ y1 ∧ 0 ≤ x2 ∧ -1 / 8 ≤ y2 ∧ y2 ≤ 1 / 8) →
      (23 / 20 : Q) * (23 / 20) < (x2 - x1) * (x2 - x1) + (y1 - y2) * (y1 - y2)) := by
  constructor
  · rintro ⟨hx1, hy1, hx2, hy2⟩
    have hv1 := (E2_cap_curvature_lower_bound (x1 * x1) (y1 * y1) (Q.sq_nonneg x1) hx1 h1).1
    have hv2 := (E2_cap_curvature_lower_bound (x2 * x2) (y2 * y2) (Q.sq_nonneg x2) hx2 h2).1
    have hy1_ge : (19 / 20 : Q) ≤ y1 :=
      le_of_sq_le_sq (by decide) hy1 (Q.le_trans (by decide : (19 / 20 : Q) * (19 / 20) ≤ 21 / 22) hv1)
    have hny2_nn : 0 ≤ -y2 := by
      have h := Q.neg_le_neg hy2; rw [show -(0 : Q) = 0 from rfl] at h; exact h
    have hny2_ge : (19 / 20 : Q) ≤ -y2 :=
      le_of_sq_le_sq (by decide) hny2_nn (by
        have hsq : (-y2) * (-y2) = y2 * y2 := by grind
        rw [hsq]
        exact Q.le_trans (by decide : (19 / 20 : Q) * (19 / 20) ≤ 21 / 22) hv2)
    have hdy : (19 / 10 : Q) ≤ y1 - y2 := by
      have h1' := Q.add_le_add_right hy1_ge (-y2)
      have h2' := Q.add_le_add_right hny2_ge (19 / 20)
      rw [Q.add_comm (-y2)] at h2'
      have h3 := Q.le_trans h2' h1'
      have hl : (19 / 20 : Q) + 19 / 20 = 19 / 10 := by decide
      have hr : y1 + -y2 = y1 - y2 := by grind
      rw [hl, hr] at h3; exact h3
    have hdy2 : (19 / 10 : Q) * (19 / 10) ≤ (y1 - y2) * (y1 - y2) := by
      have h1' := Q.mul_le_mul_of_nonneg_left hdy (by decide : (0 : Q) ≤ 19 / 10)
      have h2' := Q.mul_le_mul_of_nonneg_right hdy (Q.le_trans (by decide) hdy)
      exact Q.le_trans h1' h2'
    have h := Q.add_le_add_right (Q.sq_nonneg (x1 - x2)) ((y1 - y2) * (y1 - y2))
    rw [Q.zero_add] at h
    exact Q.le_trans hdy2 h
  · rintro ⟨hx1_lo, hx1_hi, hy1, hx2, hy2_lo, hy2_hi⟩
    have hx1_sq : x1 * x1 ≤ 1 / 64 := by
      have h1' : 0 ≤ (1 / 8 - x1) * (1 / 8 + x1) :=
        Q.mul_nonneg (Q.sub_nonneg.mpr hx1_hi) (by
          have h := Q.add_le_add_right hx1_lo (1 / 8)
          have hl : (-1 / 8 : Q) + 1 / 8 = 0 := by decide
          have hr : x1 + 1 / 8 = 1 / 8 + x1 := by grind
          rw [hl, hr] at h; exact h)
      have heq : (1 / 8 - x1) * (1 / 8 + x1) = 1 / 64 - x1 * x1 := by grind
      rw [heq] at h1'; exact Q.sub_nonneg.mp h1'
    have hy2_sq : y2 * y2 ≤ 1 / 64 := by
      have h1' : 0 ≤ (1 / 8 - y2) * (1 / 8 + y2) :=
        Q.mul_nonneg (Q.sub_nonneg.mpr hy2_hi) (by
          have h := Q.add_le_add_right hy2_lo (1 / 8)
          have hl : (-1 / 8 : Q) + 1 / 8 = 0 := by decide
          have hr : y2 + 1 / 8 = 1 / 8 + y2 := by grind
          rw [hl, hr] at h; exact h)
      have heq : (1 / 8 - y2) * (1 / 8 + y2) = 1 / 64 - y2 * y2 := by grind
      rw [heq] at h1'; exact Q.sub_nonneg.mp h1'
    have hv1 := (E2_cap_curvature_lower_bound (x1 * x1) (y1 * y1) (Q.sq_nonneg x1) hx1_sq h1).1
    have h2_sym : y2 * y2 + x2 * x2 + 2 * (y2 * y2) * (x2 * x2) = 1 := by grind
    have hu2 := (E2_cap_curvature_lower_bound (y2 * y2) (x2 * x2) (Q.sq_nonneg y2) hy2_sq h2_sym).1
    have hy1_ge : (19 / 20 : Q) ≤ y1 :=
      le_of_sq_le_sq (by decide) hy1 (Q.le_trans (by decide : (19 / 20 : Q) * (19 / 20) ≤ 21 / 22) hv1)
    have hx2_ge : (19 / 20 : Q) ≤ x2 :=
      le_of_sq_le_sq (by decide) hx2 (Q.le_trans (by decide : (19 / 20 : Q) * (19 / 20) ≤ 21 / 22) hu2)
    have hdx : (33 / 40 : Q) ≤ x2 - x1 := by
      have h1' := Q.add_le_add_right hx2_ge (-x1)
      have h2' := Q.add_le_add_right (Q.neg_le_neg hx1_hi) (19 / 20)
      rw [Q.add_comm (-x1)] at h2'
      have h3 := Q.le_trans h2' h1'
      have hl : -(1 / 8 : Q) + 19 / 20 = 33 / 40 := by decide
      have hr : x2 + -x1 = x2 - x1 := by grind
      rw [hl, hr] at h3; exact h3
    have hdy : (33 / 40 : Q) ≤ y1 - y2 := by
      have h1' := Q.add_le_add_right hy1_ge (-y2)
      have h2' := Q.add_le_add_right (Q.neg_le_neg hy2_hi) (19 / 20)
      rw [Q.add_comm (-y2)] at h2'
      have h3 := Q.le_trans h2' h1'
      have hl : -(1 / 8 : Q) + 19 / 20 = 33 / 40 := by decide
      have hr : y1 + -y2 = y1 - y2 := by grind
      rw [hl, hr] at h3; exact h3
    have hdx2 : (33 / 40 : Q) * (33 / 40) ≤ (x2 - x1) * (x2 - x1) := by
      have h1' := Q.mul_le_mul_of_nonneg_left hdx (by decide : (0 : Q) ≤ 33 / 40)
      have h2' := Q.mul_le_mul_of_nonneg_right hdx (Q.le_trans (by decide) hdx)
      exact Q.le_trans h1' h2'
    have hdy2 : (33 / 40 : Q) * (33 / 40) ≤ (y1 - y2) * (y1 - y2) := by
      have h1' := Q.mul_le_mul_of_nonneg_left hdy (by decide : (0 : Q) ≤ 33 / 40)
      have h2' := Q.mul_le_mul_of_nonneg_right hdy (Q.le_trans (by decide) hdy)
      exact Q.le_trans h1' h2'
    have hsum : (33 / 40 : Q) * (33 / 40) + (33 / 40) * (33 / 40) ≤
        (x2 - x1) * (x2 - x1) + (y1 - y2) * (y1 - y2) := by
      have h1' := Q.add_le_add_right hdx2 ((33 / 40) * (33 / 40))
      have h2' := Q.add_le_add_right hdy2 ((x2 - x1) * (x2 - x1))
      rw [Q.add_comm ((33 / 40) * _)] at h2'
      rw [Q.add_comm ((y1 - y2) * _)] at h2'
      exact Q.le_trans h1' h2'
    exact Q.lt_of_lt_of_le (by decide) hsum

/-- **Theorem 5(d) (Complete $K_4$ Cap-Transition Wojtkowski Cone Certification on $E_2(1)$):**
For any two 4-cap reflections with $c_1, c_2 \ge 18/5$ (certified by `E2_cap_curvature_lower_bound`
since $c = 2\kappa / \cos\phi \ge 2\kappa > 18/5$):
1. **Opposite-cap transitions** ($L \ge 19/10$, margin $\delta_{\text{opp}} = 71/90$):
   strict invariance in `inWojtCone c2 (71/90)` and uniform expansion `(96 / 25) * dθ ≤ dθ'` ($\ge 3.84\times$)!
2. **All $K_4$ cap transitions** (opposite or adjacent, $L \ge 23/20$, margin $\delta_{\text{all}} = 7/180$):
   strict invariance in `inWojtCone c2 (7/180)` and uniform expansion `(57 / 50) * dθ ≤ dθ'` ($\ge 1.14\times$)! -/
theorem E2_K4_cone_certified (c1 c2 L dq dθ : Q)
    (hc1 : (18 / 5 : Q) ≤ c1) (hc2 : (18 / 5 : Q) ≤ c2) :
    ((19 / 10 : Q) ≤ L → inWojtCone c1 (71 / 90) dq dθ →
      let v' := applyMat2Q (wojtStepMat c1 L) (dq, dθ)
      inWojtCone c2 (71 / 90) v'.1 v'.2 ∧ (96 / 25 : Q) * dθ ≤ v'.2) ∧
    ((23 / 20 : Q) ≤ L → inWojtCone c1 (7 / 180) dq dθ →
      let v' := applyMat2Q (wojtStepMat c1 L) (dq, dθ)
      inWojtCone c2 (7 / 180) v'.1 v'.2 ∧ (57 / 50 : Q) * dθ ≤ v'.2) := by
  have hc1_pos : 0 < c1 := Q.lt_of_lt_of_le (by decide) hc1
  have hc2_pos : 0 < c2 := Q.lt_of_lt_of_le (by decide) hc2
  have hc1_inv : 2 / c1 ≤ 5 / 9 := by
    have h1 := Q.mul_le_mul_of_nonneg_right hc1 (by decide : (0 : Q) ≤ 5 / 9)
    have hl : (18 / 5 : Q) * (5 / 9) = 2 := by decide
    rw [hl] at h1
    have h2 := Q.div_le_div_of_pos_right h1 hc1_pos
    have hr : c1 * (5 / 9) / c1 = 5 / 9 := by have hne := Q.ne_of_gt hc1_pos; grind
    rw [hr] at h2; exact h2
  have hc2_inv : 2 / c2 ≤ 5 / 9 := by
    have h1 := Q.mul_le_mul_of_nonneg_right hc2 (by decide : (0 : Q) ≤ 5 / 9)
    have hl : (18 / 5 : Q) * (5 / 9) = 2 := by decide
    rw [hl] at h1
    have h2 := Q.div_le_div_of_pos_right h1 hc2_pos
    have hr : c2 * (5 / 9) / c2 = 5 / 9 := by have hne := Q.ne_of_gt hc2_pos; grind
    rw [hr] at h2; exact h2
  have hsum_inv : 2 / c1 + 2 / c2 ≤ 10 / 9 := by
    have h1 := Q.add_le_add_right hc1_inv (2 / c2)
    have h2 := Q.add_le_add_right hc2_inv (5 / 9)
    rw [Q.add_comm (2 / c2)] at h2
    have h3 := Q.le_trans h1 h2
    have hr : (5 / 9 : Q) + 5 / 9 = 10 / 9 := by decide
    rw [hr] at h3; exact h3
  constructor
  · intro hL hin
    have hdef : 2 / c1 + 2 / c2 + 71 / 90 ≤ L := by
      have h1 := Q.add_le_add_right hsum_inv (71 / 90)
      have hr : (10 / 9 : Q) + 71 / 90 = 19 / 10 := by decide
      rw [hr] at h1
      exact Q.le_trans h1 hL
    have hres := wojtkowski_cone_invariance c1 c2 L (71 / 90) dq dθ
      hc1_pos hc2_pos (by decide) hdef hin
    have hfac : (96 / 25 : Q) ≤ 1 + c1 * (71 / 90) := by
      have h1 := Q.mul_le_mul_of_nonneg_right hc1 (by decide : (0 : Q) ≤ 71 / 90)
      have h2 := Q.add_le_add_right h1 1
      have hl : (18 / 5 : Q) * (71 / 90) + 1 = 96 / 25 := by decide
      have hr : c1 * (71 / 90) + 1 = 1 + c1 * (71 / 90) := by grind
      rw [hl, hr] at h2; exact h2
    exact ⟨hres.1, Q.le_trans (Q.mul_le_mul_of_nonneg_right hfac (Q.le_of_lt hin.1)) hres.2⟩
  · intro hL hin
    have hdef : 2 / c1 + 2 / c2 + 7 / 180 ≤ L := by
      have h1 := Q.add_le_add_right hsum_inv (7 / 180)
      have hr : (10 / 9 : Q) + 7 / 180 = 23 / 20 := by decide
      rw [hr] at h1
      exact Q.le_trans h1 hL
    have hres := wojtkowski_cone_invariance c1 c2 L (7 / 180) dq dθ
      hc1_pos hc2_pos (by decide) hdef hin
    have hfac : (57 / 50 : Q) ≤ 1 + c1 * (7 / 180) := by
      have h1 := Q.mul_le_mul_of_nonneg_right hc1 (by decide : (0 : Q) ≤ 7 / 180)
      have h2 := Q.add_le_add_right h1 1
      have hl : (18 / 5 : Q) * (7 / 180) + 1 = 57 / 50 := by decide
      have hr : c1 * (7 / 180) + 1 = 1 + c1 * (7 / 180) := by grind
      rw [hl, hr] at h2; exact h2
    exact ⟨hres.1, Q.le_trans (Q.mul_le_mul_of_nonneg_right hfac (Q.le_of_lt hin.1)) hres.2⟩

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `E2_cap_curvature_lower_bound` at the polar cap boundary
$(u, v) = (1/64, 21/22)$ on $E_2(1)$. -/
example :
    (9 / 5 : Q) * (9 / 5) * (D_E2 (1 / 64) (21 / 22) * D_E2 (1 / 64) (21 / 22) * D_E2 (1 / 64) (21 / 22)) <
      N_E2 (1 / 64) (21 / 22) * N_E2 (1 / 64) (21 / 22) :=
  (E2_cap_curvature_lower_bound (1 / 64) (21 / 22) (by decide) (by decide) (by decide)).2.2.2

/-- Non-vacuity witness for `E2_K4_cone_certified` at the worst-case $K_4$ cap parameters
$c_1 = c_2 = 18/5$, $L = 23/20$, $(dq, d\theta) = (107/180, 1)$:
output vector lies in `inWojtCone (18/5) (7/180)` with $d\theta' = 57/50 \ge 1.14$. -/
example :
    let v' := applyMat2Q (wojtStepMat (18 / 5) (23 / 20)) (107 / 180, 1)
    inWojtCone (18 / 5) (7 / 180) v'.1 v'.2 ∧ (57 / 50 : Q) * 1 ≤ v'.2 :=
  (E2_K4_cone_certified (18 / 5) (18 / 5) (23 / 20) (107 / 180) 1
    (by decide) (by decide)).2 (by decide) ⟨by decide, by decide⟩

end Billiards.SmoothOvals
