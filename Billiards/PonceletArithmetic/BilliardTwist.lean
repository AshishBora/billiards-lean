/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.PonceletArithmetic.Weierstrass

/-!
# Theorem 1: Quadratic-Twist Full-2-Torsion Reduction & Confocal Duality

For any rational confocal elliptical billiard `(a2, lam) : Q × Q` with `1 < a2`, `0 < lam`,
`lam < a2`, and `lam ≠ 1`:
1. Setting `D = -a2 * lam < 0`, the quadratic twist `twistedCurve p` is
   `V^2 = (U - D * a2)(U - D)(U - D * lam)`, carrying:
   - the `Q`-rational billiard shift point `P0_tilde p = (0, D^2)`, and
   - full `Q`-rational 2-torsion `T_a2 p`, `T_1 p`, `T_lam p` (all pairwise distinct).
2. The confocal duality involution `confocalDual p` (`Φ(a², λ) = (a²/λ, 1/λ)`) satisfies
   `confocalDual (confocalDual p) = p`, swaps elliptic (`0 < λ < 1`) and hyperbolic
   (`1 < λ < a²`) caustics, and induces an explicit `Q`-isomorphism
   `(U', V') = (U / λ⁴, V / λ⁶)` from `twistedCurve p` to `twistedCurve (confocalDual p)`
   fixing `P0_tilde` and swapping `T_lam ↔ T_1` while fixing `T_a2`.
-/

namespace Billiards.PonceletArithmetic

open Billiards.NoSlip

/-- Valid rational confocal elliptical billiard parameters `(a², λ)`:
ellipse `x²/a² + y² = 1` (`a² > 1`) with confocal caustic `x²/(a²-λ) + y²/(1-λ) = 1`
(`0 < λ < a²`, `λ ≠ 1`). -/
structure ConfocalParams where
  a2 : Q
  lam : Q
  ha2 : (1 : Q) < a2
  hlam_pos : (0 : Q) < lam
  hlam_lt : lam < a2
  hlam_ne_one : lam ≠ 1

namespace ConfocalParams

theorem ext {p q : ConfocalParams} (ha : p.a2 = q.a2) (hl : p.lam = q.lam) : p = q := by
  cases p; cases q; simp only at ha hl; subst ha; subst hl; rfl

/-- Elliptic caustic predicate: `0 < λ < 1`. -/
def isElliptic (p : ConfocalParams) : Prop := p.lam < 1

/-- Hyperbolic caustic predicate: `1 < λ < a²`. -/
def isHyperbolic (p : ConfocalParams) : Prop := 1 < p.lam

theorem elliptic_or_hyperbolic (p : ConfocalParams) : p.isElliptic ∨ p.isHyperbolic := by
  by_cases h : p.lam < 1
  · exact Or.inl h
  · right
    simp only [isHyperbolic]
    rw [Q.lt_def] at h ⊢
    have hne : p.lam.num * ((1 : Q).den : Int) ≠ (1 : Q).num * (p.lam.den : Int) := by
      intro heq
      exact p.hlam_ne_one (Q.eq_iff.mpr heq)
    omega

theorem not_both_elliptic_hyperbolic (p : ConfocalParams) :
    ¬(p.isElliptic ∧ p.isHyperbolic) := by
  rintro ⟨he, hh⟩
  exact Q.ne_of_lt (Q.lt_trans he hh) rfl

theorem a2_pos (p : ConfocalParams) : (0 : Q) < p.a2 :=
  Q.lt_trans (by decide) p.ha2

theorem a2_ne_zero (p : ConfocalParams) : p.a2 ≠ 0 :=
  Q.ne_of_gt p.a2_pos

theorem lam_ne_zero (p : ConfocalParams) : p.lam ≠ 0 :=
  Q.ne_of_gt p.hlam_pos

/-- Twist parameter `D = -a² λ < 0`. -/
def D (p : ConfocalParams) : Q := -(p.a2 * p.lam)

theorem D_neg (p : ConfocalParams) : p.D < 0 := by
  have hpos : (0 : Q) < p.a2 * p.lam := Q.mul_pos p.a2_pos p.hlam_pos
  have h := Q.neg_lt_neg hpos
  rwa [Q.neg_zero] at h

theorem D_ne_zero (p : ConfocalParams) : p.D ≠ 0 :=
  Q.ne_of_lt p.D_neg

/-- The quadratic-twisted billiard spectral curve `E_{a,λ}^{(D)}`:
`V² = (U - D a²)(U - D)(U - D λ)` with full `Q`-rational 2-torsion. -/
def twistedCurve (p : ConfocalParams) : SplitCurve where
  e1 := p.D * p.a2
  e2 := p.D
  e3 := p.D * p.lam
  h12 := by
    intro h
    have h1 : p.D * p.a2 = p.D * 1 := by rw [Q.mul_one]; exact h
    exact Q.ne_of_gt p.ha2 (Q.mul_left_cancel p.D_ne_zero h1)
  h13 := by
    intro h
    exact Q.ne_of_gt p.hlam_lt (Q.mul_left_cancel p.D_ne_zero h)
  h23 := by
    intro h
    have h1 : p.D * 1 = p.D * p.lam := by rw [Q.mul_one]; exact h
    exact p.hlam_ne_one (Q.mul_left_cancel p.D_ne_zero h1).symm

/-- The `Q`-rational billiard shift point `P̃₀ = (0, D²)` on `twistedCurve p`. -/
def P0_tilde (p : ConfocalParams) : SplitCurve.Point (twistedCurve p) :=
  .affine 0 (p.D * p.D) (by
    simp only [twistedCurve, SplitCurve.rhs, D]
    grind)

theorem P0_tilde_y_ne_zero (p : ConfocalParams) : p.D * p.D ≠ 0 := by
  intro h
  rcases Q.mul_eq_zero.mp h with h0 | h0 <;> exact p.D_ne_zero h0

/-- The three `Q`-rational 2-torsion points `T̃_{a²}`, `T̃₁`, `T̃_λ` on `twistedCurve p`. -/
def T_a2 (p : ConfocalParams) : SplitCurve.Point (twistedCurve p) :=
  SplitCurve.Point.T1 (twistedCurve p)

def T_1 (p : ConfocalParams) : SplitCurve.Point (twistedCurve p) :=
  SplitCurve.Point.T2 (twistedCurve p)

def T_lam (p : ConfocalParams) : SplitCurve.Point (twistedCurve p) :=
  SplitCurve.Point.T3 (twistedCurve p)

/-- Full `Q`-rational 2-torsion on `twistedCurve p`: `T_a2`, `T_1`, `T_lam` are pairwise distinct
non-identity 2-torsion points. -/
theorem full_two_torsion (p : ConfocalParams) :
    SplitCurve.Point.double (T_a2 p) = .O ∧
    SplitCurve.Point.double (T_1 p) = .O ∧
    SplitCurve.Point.double (T_lam p) = .O ∧
    T_a2 p ≠ .O ∧ T_1 p ≠ .O ∧ T_lam p ≠ .O ∧
    T_a2 p ≠ T_1 p ∧ T_a2 p ≠ T_lam p ∧ T_1 p ≠ T_lam p :=
  ⟨SplitCurve.Point.double_T1 _, SplitCurve.Point.double_T2 _, SplitCurve.Point.double_T3 _,
   SplitCurve.Point.T1_ne_O _, SplitCurve.Point.T2_ne_O _, SplitCurve.Point.T3_ne_O _,
   SplitCurve.Point.T1_ne_T2 _, SplitCurve.Point.T1_ne_T3 _, SplitCurve.Point.T2_ne_T3 _⟩

-- ============================================================================
-- Confocal Duality Involution Φ(a², λ) = (a²/λ, 1/λ)
-- ============================================================================

/-- Confocal duality involution `Φ(a², λ) = (a²/λ, 1/λ)`. -/
def confocalDual (p : ConfocalParams) : ConfocalParams where
  a2 := p.a2 / p.lam
  lam := 1 / p.lam
  ha2 := by
    have h := Q.div_lt_div_of_pos_right p.hlam_lt p.hlam_pos
    rwa [Q.div_self p.lam_ne_zero] at h
  hlam_pos := Q.div_pos_of_pos (by decide) p.hlam_pos
  hlam_lt := Q.div_lt_div_of_pos_right p.ha2 p.hlam_pos
  hlam_ne_one := by
    intro h
    have hmul := congrArg (fun z => z * p.lam) h
    dsimp at hmul
    rw [Q.div_mul_cancel p.lam_ne_zero, Q.one_mul] at hmul
    exact p.hlam_ne_one hmul.symm

/-- `Φ` is an involution: `Φ(Φ(p)) = p`. -/
theorem confocalDual_involutive (p : ConfocalParams) :
    confocalDual (confocalDual p) = p := by
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  apply ext
  · simp only [confocalDual]; grind
  · simp only [confocalDual]; grind

/-- `Φ` maps elliptic caustics to hyperbolic caustics. -/
theorem confocalDual_elliptic_iff (p : ConfocalParams) :
    (confocalDual p).isHyperbolic ↔ p.isElliptic := by
  simp only [isHyperbolic, isElliptic, confocalDual]
  constructor
  · intro h
    have hmul := Q.mul_lt_mul_of_pos_right h p.hlam_pos
    rwa [Q.one_mul, Q.div_mul_cancel p.lam_ne_zero] at hmul
  · intro h
    have hdiv := Q.div_lt_div_of_pos_right h p.hlam_pos
    rwa [Q.div_self p.lam_ne_zero] at hdiv

/-- `Φ` maps hyperbolic caustics to elliptic caustics. -/
theorem confocalDual_hyperbolic_iff (p : ConfocalParams) :
    (confocalDual p).isElliptic ↔ p.isHyperbolic := by
  simp only [isHyperbolic, isElliptic, confocalDual]
  constructor
  · intro h
    have hmul := Q.mul_lt_mul_of_pos_right h p.hlam_pos
    rwa [Q.one_mul, Q.div_mul_cancel p.lam_ne_zero] at hmul
  · intro h
    have hdiv := Q.div_lt_div_of_pos_right h p.hlam_pos
    rwa [Q.div_self p.lam_ne_zero] at hdiv

/-- Exact `Q`-isomorphism `ψ : E_{a,λ}^{(D)} → E_{Φ(a²,λ)}^{(D')}` given by
`(U, V) ↦ (U / λ⁴, V / λ⁶)`. -/
def dualIso (p : ConfocalParams) :
    SplitCurve.Point (twistedCurve p) → SplitCurve.Point (twistedCurve (confocalDual p))
  | .O => .O
  | .affine U V h_on =>
    .affine (U / (p.lam ^ 4)) (V / (p.lam ^ 6)) (by
      simp only [twistedCurve, confocalDual, SplitCurve.rhs, D] at h_on ⊢
      have hl : p.lam ≠ 0 := p.lam_ne_zero
      have hne_pow : ∀ n : Nat, p.lam ^ n ≠ 0 := by
        intro n
        induction n with
        | zero => exact by rw [Q.pow_zero]; decide
        | succ k ih =>
          intro h
          rcases Q.mul_eq_zero.mp h with h1 | h2
          · exact ih h1
          · exact hl h2
      have h4 : p.lam ^ 4 ≠ 0 := hne_pow 4
      have h6 : p.lam ^ 6 ≠ 0 := hne_pow 6
      have h12 : p.lam ^ 12 ≠ 0 := hne_pow 12
      have hc6 : (V / p.lam ^ 6) * (V / p.lam ^ 6) * p.lam ^ 12 = V * V := by
        clear h_on hne_pow h4 h12
        have hp : p.lam ^ 12 = p.lam ^ 6 * p.lam ^ 6 := by grind
        rw [hp]
        have hmul : (V / p.lam ^ 6) * p.lam ^ 6 = V := Q.div_mul_cancel h6
        grind
      have hc4 : (U / p.lam ^ 4) * p.lam ^ 4 = U := Q.div_mul_cancel h4
      have hinv : p.lam * (1 / p.lam) = 1 := by
        rw [Q.div_eq_mul_inv, Q.one_mul, Q.mul_inv_cancel hl]
      apply Q.mul_right_cancel h12
      rw [hc6, h_on]
      have h12_split : p.lam ^ 12 = p.lam ^ 4 * p.lam ^ 4 * p.lam ^ 4 := by clear h_on; grind
      rw [h12_split]
      have hfa : (U / p.lam ^ 4 - -(p.a2 / p.lam * (1 / p.lam)) * (p.a2 / p.lam)) * p.lam ^ 4 =
          U - -(p.a2 * p.lam) * p.a2 := by clear h_on hne_pow h6 h12 hc6 h12_split; grind
      have hfb : (U / p.lam ^ 4 - -(p.a2 / p.lam * (1 / p.lam))) * p.lam ^ 4 =
          U - -(p.a2 * p.lam) * p.lam := by clear h_on hne_pow h6 h12 hc6 h12_split; grind
      have hfc : (U / p.lam ^ 4 - -(p.a2 / p.lam * (1 / p.lam)) * (1 / p.lam)) * p.lam ^ 4 =
          U - -(p.a2 * p.lam) := by clear h_on hne_pow h6 h12 hc6 h12_split; grind
      clear h_on hne_pow h4 h6 h12 hc6 hc4 hinv h12_split
      grind)

/-- The duality isomorphism fixes `P̃₀`. -/
theorem dualIso_P0 (p : ConfocalParams) :
    dualIso p (P0_tilde p) = P0_tilde (confocalDual p) := by
  simp only [dualIso, P0_tilde, confocalDual, D]
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  exact SplitCurve.Point.affine_inj (by grind) (by grind)

/-- The duality isomorphism fixes `T̃_{a²}`. -/
theorem dualIso_T_a2 (p : ConfocalParams) :
    dualIso p (T_a2 p) = T_a2 (confocalDual p) := by
  simp only [dualIso, T_a2, SplitCurve.Point.T1, twistedCurve, confocalDual, D]
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  exact SplitCurve.Point.affine_inj (by grind) (by grind)

/-- The duality isomorphism maps `T̃_λ` to `T̃₁`. -/
theorem dualIso_T_lam (p : ConfocalParams) :
    dualIso p (T_lam p) = T_1 (confocalDual p) := by
  simp only [dualIso, T_lam, T_1, SplitCurve.Point.T3, SplitCurve.Point.T2,
    twistedCurve, confocalDual, D]
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  exact SplitCurve.Point.affine_inj (by grind) (by grind)

/-- The duality isomorphism maps `T̃₁` to `T̃_λ`. -/
theorem dualIso_T_1 (p : ConfocalParams) :
    dualIso p (T_1 p) = T_lam (confocalDual p) := by
  simp only [dualIso, T_1, T_lam, SplitCurve.Point.T2, SplitCurve.Point.T3,
    twistedCurve, confocalDual, D]
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  exact SplitCurve.Point.affine_inj (by grind) (by grind)

/-- `dualIso` is a two-sided inverse to `dualIso (confocalDual p)` on coordinates. -/
theorem dualIso_involutive_coords (p : ConfocalParams) (U V : Q) :
    (U / (p.lam ^ 4)) / ((1 / p.lam) ^ 4) = U ∧
    (V / (p.lam ^ 6)) / ((1 / p.lam) ^ 6) = V := by
  have hl : p.lam ≠ 0 := p.lam_ne_zero
  constructor <;> grind

-- Concrete non-vacuity witness for Theorem 1: `(a², λ) = (2, 2/3)` and its dual `(3, 3/2)`
example :
    let p : ConfocalParams := ⟨2, (2 : Q) / 3, by decide, by decide, by decide, by decide⟩
    p.isElliptic ∧ (confocalDual p).isHyperbolic ∧
    (confocalDual p).a2 = 3 ∧ (confocalDual p).lam = (3 : Q) / 2 := by
  simp only [isElliptic, isHyperbolic, confocalDual]
  decide

end ConfocalParams

end Billiards.PonceletArithmetic
