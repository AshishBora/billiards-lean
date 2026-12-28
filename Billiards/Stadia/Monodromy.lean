/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Part IV, Module 1: Exact $2 \times 2$ Wavefront Monodromy Algebra (`Billiards/Stadia/Monodromy.lean`)

Provides the exact rational $2 \times 2$ billiard-differential algebra over `Q` in oriented
perpendicular wavefront coordinates $(dq, d\theta)$:
- Free flight $F(L) = \begin{pmatrix} 1 & L \\ 0 & 1 \end{pmatrix}$ (`flightMat L`), $\det F = 1$.
- Specular reflection $R(c) = \begin{pmatrix} -1 & 0 \\ c & -1 \end{pmatrix}$ (`reflMat c`), $\det R = 1$.
- Flat-wall unfolding: $R(0) = -I$ commutes with every $F(L)$ (`reflMat_zero_comm_flight`).
- **Theorem 1 (Universal Symmetric Monodromy Trace Factorization):**
  - `half_period_trace_general`
  - `half_period_trace_factor_eq_c`
  - `half_period_trace_factor_eq_L`
  - `full_period_trace_sq`
  - `elliptic_iff_box_hyperbola`
-/

namespace Billiards.Stadia

open Billiards.NoSlip

/-- Exact $2 \times 2$ matrix over `Q` with entries `[[a, b], [c, d]]`. -/
structure Mat2Q where
  a : Q
  b : Q
  c : Q
  d : Q
deriving DecidableEq

namespace Mat2Q

theorem ext {M N : Mat2Q} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M; cases N; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl

/-- The $2 \times 2$ identity matrix $I$. -/
def id : Mat2Q := ⟨1, 0, 0, 1⟩

/-- Negation $-M$. -/
def neg (M : Mat2Q) : Mat2Q := ⟨-M.a, -M.b, -M.c, -M.d⟩

/-- Matrix multiplication $M \cdot N$. -/
def mul (M N : Mat2Q) : Mat2Q :=
  ⟨M.a * N.a + M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.c * N.b + M.d * N.d⟩

/-- Matrix trace $\operatorname{tr}(M) = a + d$. -/
def tr (M : Mat2Q) : Q := M.a + M.d

/-- Matrix determinant $\det(M) = ad - bc$. -/
def det (M : Mat2Q) : Q := M.a * M.d - M.b * M.c

/-- Specular reflection differential $R(c) = \begin{pmatrix} -1 & 0 \\ c & -1 \end{pmatrix}$. -/
def reflMat (c : Q) : Mat2Q := ⟨-1, 0, c, -1⟩

/-- Free-flight differential $F(L) = \begin{pmatrix} 1 & L \\ 0 & 1 \end{pmatrix}$. -/
def flightMat (L : Q) : Mat2Q := ⟨1, L, 0, 1⟩

theorem reflMat_det (c : Q) : (reflMat c).det = 1 := by
  simp only [reflMat, det]; grind

theorem flightMat_det (L : Q) : (flightMat L).det = 1 := by
  simp only [flightMat, det]; grind

theorem mul_det (M N : Mat2Q) : (M.mul N).det = M.det * N.det := by
  simp only [mul, det]; grind

/-- Flat-wall reflection $R(0) = -I$ commutes with every free flight $F(L)$. -/
theorem reflMat_zero_comm_flight (L : Q) :
    (reflMat 0).mul (flightMat L) = (flightMat L).mul (reflMat 0) := by
  apply ext <;> simp only [reflMat, flightMat, mul] <;> grind

theorem flightMat_add (L1 L2 : Q) :
    (flightMat L1).mul (flightMat L2) = flightMat (L1 + L2) := by
  apply ext <;> simp only [flightMat, mul] <;> grind

/-- **Theorem 1(a):** Exact general half-period trace identity for two curved reflections
`R(c1) F(L1) R(c2) F(L2)`. -/
theorem half_period_trace_general (c1 L1 c2 L2 : Q) :
    (((reflMat c1).mul (flightMat L1)).mul ((reflMat c2).mul (flightMat L2))).tr =
    2 - (c1 + c2) * (L1 + L2) + c1 * c2 * L1 * L2 := by
  simp only [reflMat, flightMat, mul, tr]; grind

/-- **Theorem 1(b):** Exact bilinear factorization for equal reflection strengths $c_1 = c_2 = c$. -/
theorem half_period_trace_factor_eq_c (c L1 L2 : Q) :
    (((reflMat c).mul (flightMat L1)).mul ((reflMat c).mul (flightMat L2))).tr + 2 =
    (c * L1 - 2) * (c * L2 - 2) := by
  rw [half_period_trace_general]; grind

/-- **Theorem 1(b'):** Exact bilinear factorization for equal flight lengths $L_1 = L_2 = L$. -/
theorem half_period_trace_factor_eq_L (c1 c2 L : Q) :
    (((reflMat c1).mul (flightMat L)).mul ((reflMat c2).mul (flightMat L))).tr + 2 =
    (c1 * L - 2) * (c2 * L - 2) := by
  rw [half_period_trace_general]; grind

/-- **Theorem 1 (Full-Period Trace):** For any $H \in \mathrm{SL}(2, \mathbb{Q})$,
$\operatorname{tr}(H^2) = \operatorname{tr}(H)^2 - 2$. -/
theorem full_period_trace_sq (H : Mat2Q) (hdet : H.det = 1) :
    (H.mul H).tr = H.tr * H.tr - 2 := by
  simp only [det, mul, tr] at hdet ⊢; grind

/-- **Theorem 1(c):** Exact ellipticity equivalence: for symmetric $c_1 = c_2 = c$,
$-2 < \operatorname{tr}(H) < 2 \iff 0 < (c L_1 - 2)(c L_2 - 2) < 4$. -/
theorem elliptic_iff_box_hyperbola (c L1 L2 : Q) :
    let trH := (((reflMat c).mul (flightMat L1)).mul ((reflMat c).mul (flightMat L2))).tr
    (-2 < trH ∧ trH < 2) ↔
    (0 < (c * L1 - 2) * (c * L2 - 2) ∧ (c * L1 - 2) * (c * L2 - 2) < 4) := by
  intro trH
  have hfac : trH + 2 = (c * L1 - 2) * (c * L2 - 2) := half_period_trace_factor_eq_c c L1 L2
  rw [← hfac]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := Q.add_lt_add_right h1 2
      have hz : (-2 : Q) + 2 = 0 := by grind
      rw [hz] at h1'; exact h1'
    · have h2' := Q.add_lt_add_right h2 2
      have h4 : (2 : Q) + 2 = 4 := by grind
      rw [h4] at h2'; exact h2'
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := Q.add_lt_add_right h1 (-2)
      have hl : (0 : Q) + -2 = -2 := by grind
      have hr : trH + 2 + -2 = trH := by grind
      rw [hl, hr] at h1'; exact h1'
    · have h2' := Q.add_lt_add_right h2 (-2)
      have hl : trH + 2 + -2 = trH := by grind
      have hr : (4 : Q) + -2 = 2 := by grind
      rw [hl, hr] at h2'; exact h2'

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `full_period_trace_sq`: `H = R(1) F(1) R(1) F(1)` has `det = 1`
and `tr(H) = -1`, so `tr(H²) = (-1)² - 2 = -1`. -/
example :
    let H := ((reflMat 1).mul (flightMat 1)).mul ((reflMat 1).mul (flightMat 1))
    (H.mul H).tr = H.tr * H.tr - 2 := by
  apply full_period_trace_sq
  rw [mul_det, mul_det, reflMat_det, flightMat_det]
  decide

/-- Non-vacuity witness for `elliptic_iff_box_hyperbola`: at `c = 1, L1 = 1, L2 = 1`,
`(c L1 - 2)(c L2 - 2) = 1 ∈ (0, 4)` and `tr(H) = -1 ∈ (-2, 2)`. -/
example :
    let trH := (((reflMat 1).mul (flightMat 1)).mul ((reflMat 1).mul (flightMat 1))).tr
    (-2 : Q) < trH ∧ trH < 2 :=
  (elliptic_iff_box_hyperbola 1 1 1).mpr (by decide)

end Mat2Q

end Billiards.Stadia
