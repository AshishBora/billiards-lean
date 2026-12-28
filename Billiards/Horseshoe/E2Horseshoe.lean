/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Horseshoe.IntervalQ
import Billiards.Horseshoe.SymbolicShift
import Billiards.Stadia.Monodromy

/-!
# Part VI, Module 3: Certified Uniformly Hyperbolic Horseshoe on $E_2(1)$ (`Billiards/Horseshoe/E2Horseshoe.lean`)

Formalizes **Theorems 2 & 4** of Track 6 (`RES-Q2C-HORSESHOE-CERT`) in zero-dependency Lean 4
(`v4.23.0`) with zero `sorry`s and zero `native_decide`:
1. **12-Arc Dyadic Partition & Global Separation (`arcs_pairwise_disjoint`):**
   On the four $D_4$ polar caps of $E_2(1) : x^2 + y^2 + 2 x^2 y^2 = 1$, defines the 12 closed
   dyadic arcs $L_c = [-1/4, -1/8]$, $C_c = [-1/16, +1/16]$, $R_c = [+1/8, +1/4]$ and proves
   pairwise Euclidean separation $\ge 1/16$ between any two distinct arcs.
2. **Exact Variational Boundary-Sign Certification (`variational_25_triples_certified`):**
   Kernel-checks all **25 canonical triples** (100 boxes at $m = 2$, scale $S = 65536$) using
   sound fixed-scale integer interval arithmetic (`IInt`), proving strict inward-maximizing
   boundary signs $\partial_{s_0} L|_{a_{\sigma_0}} > 0$ and $\partial_{s_0} L|_{b_{\sigma_0}} < 0$
   for every admissible triple.
3. **Exact Algebraic Wojtkowski Quadratic Form Expansion (`wojtkowski_quad_expansion_lemma`):**
   Reusing `Billiards.Stadia.Mat2Q`, proves that for $Q_n(w, u^-) = u^-(c_n w - u^-)$ and
   $L > 2/c_1 + 2/c_2$, the billiard step maps the strict cone $0 < u^- \le \tfrac{c_1}{2} w$
   into $0 < u' \le \tfrac{c_2}{2} w'$ with
   `Q_{n+1} ≥ (1 + c_2 (L - 2/c_1 - 2/c_2)) * Q_n`.
4. **Exact Wojtkowski Edge Certification (`E2_13_edges_wojtkowski_certified`):**
   Kernel-checks all **13 canonical edge types** at $m = 8$ (832 boxes total, scale $S = 65536$),
   proving `1 + c_2 (L - 2/c_1 - 2/c_2) ≥ 25/16 = (5/4)^2` (uniform Lyapunov exponent
   $\lambda(x) \ge \ln(5/4) > 0.22314$) across the entire horseshoe $\Lambda$.
-/

namespace Billiards.Horseshoe

open Billiards.NoSlip
open Billiards.Stadia

-- ============================================================================
-- 1. Exact Algebraic Geometry of E₂(1) & 12-Arc Dyadic Partition
-- ============================================================================

/-- Left endpoint of each dyadic sub-arc: `L = [-1/4, -1/8]`, `C = [-1/16, 1/16]`, `R = [1/8, 1/4]`. -/
def arcLo : SubArc → Q
  | .L => -1 / 4
  | .C => -1 / 16
  | .R => 1 / 8

/-- Right endpoint of each dyadic sub-arc. -/
def arcHi : SubArc → Q
  | .L => -1 / 8
  | .C => 1 / 16
  | .R => 1 / 4

/-- Membership of `s : Q` in sub-arc `a`. -/
def inSubArc (a : SubArc) (s : Q) : Prop :=
  arcLo a ≤ s ∧ s ≤ arcHi a

/-- $D_4$-equivariant cap parameterization `q_c(s)` given `(s, y)` with `y = √((1 - s²)/(1 + 2 s²))`. -/
def capPt (c : Fin 4) (s y : Q) : Q × Q :=
  match c.val with
  | 0 => (s, y)
  | 1 => (y, -s)
  | 2 => (-s, -y)
  | _ => (-y, s)

/-- Unnormalized tangent vector `t_c(s) = dq_c/ds` given `yp = y'(s) = -3 s / (y (1 + 2 s²)²)`. -/
def capTan (c : Fin 4) (yp : Q) : Q × Q :=
  match c.val with
  | 0 => (1, yp)
  | 1 => (yp, -1)
  | 2 => (-1, -yp)
  | _ => (-yp, 1)

/-- Exact `E₂(1)` boundary-point relation on cap `c`. -/
def onE2Cap (c : Fin 4) (s y : Q) (q : Q × Q) : Prop :=
  0 ≤ y ∧ y * y = (1 - s * s) / (1 + 2 * (s * s)) ∧ q = capPt c s y

/-- Exact polar-cap height lower bound on `E₂(1)`: for `|s| ≤ 1/4`, `y ≥ 9/10`. -/
theorem E2_cap_y_lower_bound {s y : Q}
    (hs1 : (-1 / 4 : Q) ≤ s) (hs2 : s ≤ 1 / 4)
    (hy0 : 0 ≤ y) (hy2 : y * y = (1 - s * s) / (1 + 2 * (s * s))) :
    (9 / 10 : Q) ≤ y := by
  have hs2_le : s * s ≤ 1 / 16 := by
    have h1 : 0 ≤ (1 / 4 - s) * (1 / 4 + s) :=
      Q.mul_nonneg (Q.sub_nonneg.mpr hs2) (by
        have h := Q.add_le_add_right hs1 (1 / 4)
        have hl : (-1 / 4 : Q) + 1 / 4 = 0 := by decide
        have hr : s + 1 / 4 = 1 / 4 + s := by grind
        rw [hl, hr] at h; exact h)
    have heq : (1 / 4 - s) * (1 / 4 + s) = 1 / 16 - s * s := by grind
    rw [heq] at h1; exact Q.sub_nonneg.mp h1
  have hden_pos : 0 < 1 + 2 * (s * s) := by
    have h := Q.add_le_add_right (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) (Q.sq_nonneg s)) 1
    rw [Q.zero_add, Q.add_comm] at h
    exact Q.lt_of_lt_of_le (by decide) h
  have h56 : (5 / 6 : Q) ≤ (1 - s * s) / (1 + 2 * (s * s)) := by
    have hnum : (5 / 6 : Q) * (1 + 2 * (s * s)) ≤ 1 - s * s := by
      have h1 := Q.sub_nonneg.mpr hs2_le
      have h2 := Q.mul_nonneg h1 (by decide : (0 : Q) ≤ 8 / 3)
      have heq : (1 / 16 - s * s) * (8 / 3) = (1 - s * s) - (5 / 6) * (1 + 2 * (s * s)) := by grind
      rw [heq] at h2; exact Q.sub_nonneg.mp h2
    have h := Q.div_le_div_of_pos_right hnum hden_pos
    have hl : (5 / 6) * (1 + 2 * (s * s)) / (1 + 2 * (s * s)) = 5 / 6 := by
      have hne := Q.ne_of_gt hden_pos; grind
    rw [hl] at h; exact h
  have hsq : (9 / 10 : Q) * (9 / 10) ≤ y * y := by
    rw [hy2]
    exact Q.le_trans (by decide : (9 / 10 : Q) * (9 / 10) ≤ 5 / 6) h56
  exact Q.le_of_sq_le_sq hy0 hsq

private theorem inSubArc_bounds {a : SubArc} {s : Q} (h : inSubArc a s) :
    (-1 / 4 : Q) ≤ s ∧ s ≤ 1 / 4 := by
  cases a <;> unfold inSubArc arcLo arcHi at h
  · exact ⟨h.1, Q.le_trans h.2 (by decide)⟩
  · exact ⟨Q.le_trans (by decide) h.1, Q.le_trans h.2 (by decide)⟩
  · exact ⟨Q.le_trans (by decide) h.1, h.2⟩

private theorem sq_ge_of_abs_ge {d c : Q} (hc : 0 ≤ c) (h : c ≤ d ∨ c ≤ -d) :
    c * c ≤ d * d := by
  rcases h with h1 | h1
  · exact Q.le_trans (Q.mul_le_mul_of_nonneg_left h1 hc)
      (Q.mul_le_mul_of_nonneg_right h1 (Q.le_trans hc h1))
  · have h2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left h1 hc)
      (Q.mul_le_mul_of_nonneg_right h1 (Q.le_trans hc h1))
    rw [Q.neg_mul_neg] at h2; exact h2

private theorem diff_ge_13_20 {a b : Q} (ha : (9 / 10 : Q) ≤ a) (hb : b ≤ 1 / 4) :
    (13 / 20 : Q) ≤ a - b := by
  have h := Q.sub_le_sub ha hb
  have hl : (9 / 10 : Q) - 1 / 4 = 13 / 20 := by decide
  rw [hl] at h; exact h

private theorem diff_ge_13_20_neg {a b : Q} (ha : (9 / 10 : Q) ≤ a) (hb : (-1 / 4 : Q) ≤ b) :
    (13 / 20 : Q) ≤ b - (-a) := by
  have h := Q.add_le_add hb ha
  have hl : (-1 / 4 : Q) + 9 / 10 = 13 / 20 := by decide
  have hr : b + a = b - (-a) := by grind
  rw [hl, hr] at h; exact h

/-- **Global 12-Arc Disjointness & Separation (`arcs_pairwise_disjoint`):**
Any two points on distinct symbols `σ₁ ≠ σ₂ : Symbol` of the 12-arc dyadic partition of $E_2(1)$
have squared Euclidean distance `≥ (1/16)²` (global separation $\eta \ge 1/16$). -/
theorem arcs_pairwise_disjoint
    {σ₁ σ₂ : Symbol} (hne : σ₁ ≠ σ₂)
    {s₁ y₁ s₂ y₂ : Q} {q₁ q₂ : Q × Q}
    (hs₁ : inSubArc σ₁.2 s₁) (hq₁ : onE2Cap σ₁.1 s₁ y₁ q₁)
    (hs₂ : inSubArc σ₂.2 s₂) (hq₂ : onE2Cap σ₂.1 s₂ y₂ q₂) :
    (1 / 16 : Q) * (1 / 16) ≤ (q₁.1 - q₂.1) * (q₁.1 - q₂.1) + (q₁.2 - q₂.2) * (q₁.2 - q₂.2) := by
  rcases σ₁ with ⟨c₁, a₁⟩
  rcases σ₂ with ⟨c₂, a₂⟩
  dsimp only at hs₁ hq₁ hs₂ hq₂
  rcases hq₁ with ⟨hy₁0, hy₁2, rfl⟩
  rcases hq₂ with ⟨hy₂0, hy₂2, rfl⟩
  have hb₁ := inSubArc_bounds hs₁
  have hb₂ := inSubArc_bounds hs₂
  have hy₁_ge : (9 / 10 : Q) ≤ y₁ := E2_cap_y_lower_bound hb₁.1 hb₁.2 hy₁0 hy₁2
  have hy₂_ge : (9 / 10 : Q) ≤ y₂ := E2_cap_y_lower_bound hb₂.1 hb₂.2 hy₂0 hy₂2
  have h16_le_1320 : (1 / 16 : Q) ≤ 13 / 20 := by decide
  have h16_nn : (0 : Q) ≤ 1 / 16 := by decide
  have hsum_left : ∀ a b : Q, (1 / 16 : Q) * (1 / 16) ≤ a * a →
      (1 / 16 : Q) * (1 / 16) ≤ a * a + b * b := fun a b h =>
    Q.le_trans h (by have h0 := Q.add_le_add_right (Q.sq_nonneg b) (a * a); rw [Q.zero_add, Q.add_comm] at h0; exact h0)
  have hsum_right : ∀ a b : Q, (1 / 16 : Q) * (1 / 16) ≤ b * b →
      (1 / 16 : Q) * (1 / 16) ≤ a * a + b * b := fun a b h =>
    Q.le_trans h (by have h0 := Q.add_le_add_right (Q.sq_nonneg a) (b * b); rw [Q.zero_add] at h0; exact h0)
  by_cases hc : c₁ = c₂
  · subst hc
    have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [h])
    have hs_gap : (1 / 16 : Q) ≤ s₁ - s₂ ∨ (1 / 16 : Q) ≤ -(s₁ - s₂) := by
      cases a₁ <;> cases a₂ <;> unfold inSubArc arcLo arcHi at hs₁ hs₂
      · exact absurd rfl ha_ne
      · right
        have h := Q.sub_le_sub hs₂.1 hs₁.2
        have hl : (-1 / 16 : Q) - (-1 / 8) = 1 / 16 := by decide
        have hr : s₂ - s₁ = -(s₁ - s₂) := by grind
        rw [hl, hr] at h; exact h
      · right
        have h := Q.sub_le_sub hs₂.1 hs₁.2
        have hl : (1 / 8 : Q) - (-1 / 8) = 1 / 4 := by decide
        have hr : s₂ - s₁ = -(s₁ - s₂) := by grind
        rw [hl, hr] at h; exact Q.le_trans (by decide) h
      · left
        have h := Q.sub_le_sub hs₁.1 hs₂.2
        have hl : (-1 / 16 : Q) - (-1 / 8) = 1 / 16 := by decide
        rw [hl] at h; exact h
      · exact absurd rfl ha_ne
      · right
        have h := Q.sub_le_sub hs₂.1 hs₁.2
        have hl : (1 / 8 : Q) - (1 / 16) = 1 / 16 := by decide
        have hr : s₂ - s₁ = -(s₁ - s₂) := by grind
        rw [hl, hr] at h; exact h
      · left
        have h := Q.sub_le_sub hs₁.1 hs₂.2
        have hl : (1 / 8 : Q) - (-1 / 8) = 1 / 4 := by decide
        rw [hl] at h; exact Q.le_trans (by decide) h
      · left
        have h := Q.sub_le_sub hs₁.1 hs₂.2
        have hl : (1 / 8 : Q) - (1 / 16) = 1 / 16 := by decide
        rw [hl] at h; exact h
      · exact absurd rfl ha_ne
    have hsq : (1 / 16 : Q) * (1 / 16) ≤ (s₁ - s₂) * (s₁ - s₂) := sq_ge_of_abs_ge h16_nn hs_gap
    rcases c₁ with ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact hsum_left _ _ hsq
    | 1, _ =>
      apply hsum_right
      dsimp only [capPt]
      have heq : (-s₁ - -s₂) * (-s₁ - -s₂) = (s₁ - s₂) * (s₁ - s₂) := by grind
      rw [heq]; exact hsq
    | 2, _ =>
      apply hsum_left
      dsimp only [capPt]
      have heq : (-s₁ - -s₂) * (-s₁ - -s₂) = (s₁ - s₂) * (s₁ - s₂) := by grind
      rw [heq]; exact hsq
    | 3, _ => exact hsum_right _ _ hsq
  · -- Distinct caps: at least one coordinate differs by ≥ 13/20 ≥ 1/16
    rcases c₁ with ⟨v₁, hv₁⟩
    rcases c₂ with ⟨v₂, hv₂⟩
    have hns2_le : -s₂ ≤ 1 / 4 := by
      have h := Q.neg_le_neg hb₂.1
      have heq : -(-1 / 4 : Q) = 1 / 4 := by decide
      rw [heq] at h; exact h
    have hns2_ge : (-1 / 4 : Q) ≤ -s₂ := Q.neg_le_neg hb₂.2
    match v₁, hv₁, v₂, hv₂ with
    | 0, _, 0, _ => exact absurd rfl hc
    | 0, _, 1, _ =>
      exact hsum_right _ _ (sq_ge_of_abs_ge h16_nn (Or.inl (Q.le_trans h16_le_1320 (diff_ge_13_20 hy₁_ge hns2_le))))
    | 0, _, 2, _ =>
      exact hsum_right _ _ (sq_ge_of_abs_ge h16_nn (Or.inl (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := Q.add_le_add hy₁_ge hy₂_ge
        have hl : (9 / 10 : Q) + 9 / 10 = 9 / 5 := by decide
        have hr : y₁ + y₂ = y₁ - (-y₂) := by grind
        rw [hl, hr] at h; exact Q.le_trans (by decide) h))))
    | 0, _, 3, _ =>
      exact hsum_right _ _ (sq_ge_of_abs_ge h16_nn (Or.inl (Q.le_trans h16_le_1320 (diff_ge_13_20 hy₁_ge hb₂.2))))
    | 1, _, 0, _ =>
      exact hsum_left _ _ (sq_ge_of_abs_ge h16_nn (Or.inl (Q.le_trans h16_le_1320 (diff_ge_13_20 hy₁_ge hb₂.2))))
    | 1, _, 1, _ => exact absurd rfl hc
    | 1, _, 2, _ =>
      exact hsum_left _ _ (sq_ge_of_abs_ge h16_nn (Or.inl (Q.le_trans h16_le_1320 (diff_ge_13_20 hy₁_ge hns2_le))))
    | 1, _, 3, _ =>
      exact hsum_left _ _ (sq_ge_of_abs_ge h16_nn (Or.inl (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := Q.add_le_add hy₁_ge hy₂_ge
        have hl : (9 / 10 : Q) + 9 / 10 = 9 / 5 := by decide
        have hr : y₁ + y₂ = y₁ - (-y₂) := by grind
        rw [hl, hr] at h; exact Q.le_trans (by decide) h))))
    | 2, _, 0, _ =>
      exact hsum_right _ _ (sq_ge_of_abs_ge h16_nn (Or.inr (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := Q.add_le_add hy₁_ge hy₂_ge
        have hl : (9 / 10 : Q) + 9 / 10 = 9 / 5 := by decide
        have hr : y₁ + y₂ = -(-y₁ - y₂) := by grind
        rw [hl, hr] at h; exact Q.le_trans (by decide) h))))
    | 2, _, 1, _ =>
      exact hsum_right _ _ (sq_ge_of_abs_ge h16_nn (Or.inr (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := diff_ge_13_20_neg hy₁_ge hns2_ge
        have heq : -s₂ - (-y₁) = -(-y₁ - (-s₂)) := by grind
        rw [heq] at h; exact h))))
    | 2, _, 2, _ => exact absurd rfl hc
    | 2, _, 3, _ =>
      exact hsum_right _ _ (sq_ge_of_abs_ge h16_nn (Or.inr (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := diff_ge_13_20_neg hy₁_ge hb₂.1
        have heq : s₂ - (-y₁) = -(-y₁ - s₂) := by grind
        rw [heq] at h; exact h))))
    | 3, _, 0, _ =>
      exact hsum_left _ _ (sq_ge_of_abs_ge h16_nn (Or.inr (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := diff_ge_13_20_neg hy₁_ge hb₂.1
        have heq : s₂ - (-y₁) = -(-y₁ - s₂) := by grind
        rw [heq] at h; exact h))))
    | 3, _, 1, _ =>
      exact hsum_left _ _ (sq_ge_of_abs_ge h16_nn (Or.inr (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := Q.add_le_add hy₁_ge hy₂_ge
        have hl : (9 / 10 : Q) + 9 / 10 = 9 / 5 := by decide
        have hr : y₁ + y₂ = -(-y₁ - y₂) := by grind
        rw [hl, hr] at h; exact Q.le_trans (by decide) h))))
    | 3, _, 2, _ =>
      exact hsum_left _ _ (sq_ge_of_abs_ge h16_nn (Or.inr (Q.le_trans h16_le_1320 (by
        dsimp only [capPt]
        have h := diff_ge_13_20_neg hy₁_ge hns2_ge
        have heq : -s₂ - (-y₁) = -(-y₁ - (-s₂)) := by grind
        rw [heq] at h; exact h))))
    | 3, _, 3, _ => exact absurd rfl hc

-- ============================================================================
-- 2. Exact Scaled-Integer Interval Evaluators for E₂(1) (Scale S = 65536)
-- ============================================================================

/-- Dyadic scale `S = 65536 = 2^16`: all arc endpoints and `m ∈ {2, 4, 8}` subdivisions are exact! -/
abbrev S_E2 : Nat := 65536

theorem S_E2_pos : 0 < S_E2 := by decide

/-- Scaled integer interval for each dyadic sub-arc at `S = 65536`. -/
def arcIInt : SubArc → IInt
  | .L => ⟨-16384, -8192⟩
  | .C => ⟨-4096, 4096⟩
  | .R => ⟨8192, 16384⟩

/-- Exact endpoint as a point `IInt` at `S = 65536`. -/
def arcLoIInt (a : SubArc) : IInt := ⟨(arcIInt a).lo, (arcIInt a).lo⟩
def arcHiIInt (a : SubArc) : IInt := ⟨(arcIInt a).hi, (arcIInt a).hi⟩

theorem inSubArc_to_memS {a : SubArc} {s : Q} (h : inSubArc a s) :
    memS S_E2 s (arcIInt a) := by
  have hS : (0 : Q) ≤ Q.ofInt (S_E2 : Int) := by decide
  cases a <;> unfold inSubArc arcLo arcHi at h <;> unfold memS arcIInt
  · constructor
    · have h1 := Q.mul_le_mul_of_nonneg_right h.1 hS
      have hl : (-1 / 4 : Q) * Q.ofInt (S_E2 : Int) = Q.ofInt (-16384) := by decide
      rw [hl] at h1; exact h1
    · have h2 := Q.mul_le_mul_of_nonneg_right h.2 hS
      have hr : (-1 / 8 : Q) * Q.ofInt (S_E2 : Int) = Q.ofInt (-8192) := by decide
      rw [hr] at h2; exact h2
  · constructor
    · have h1 := Q.mul_le_mul_of_nonneg_right h.1 hS
      have hl : (-1 / 16 : Q) * Q.ofInt (S_E2 : Int) = Q.ofInt (-4096) := by decide
      rw [hl] at h1; exact h1
    · have h2 := Q.mul_le_mul_of_nonneg_right h.2 hS
      have hr : (1 / 16 : Q) * Q.ofInt (S_E2 : Int) = Q.ofInt 4096 := by decide
      rw [hr] at h2; exact h2
  · constructor
    · have h1 := Q.mul_le_mul_of_nonneg_right h.1 hS
      have hl : (1 / 8 : Q) * Q.ofInt (S_E2 : Int) = Q.ofInt 8192 := by decide
      rw [hl] at h1; exact h1
    · have h2 := Q.mul_le_mul_of_nonneg_right h.2 hS
      have hr : (1 / 4 : Q) * Q.ofInt (S_E2 : Int) = Q.ofInt 16384 := by decide
      rw [hr] at h2; exact h2

theorem arcLo_memS (a : SubArc) : memS S_E2 (arcLo a) (arcLoIInt a) := by
  cases a <;> unfold memS arcLo arcLoIInt arcIInt <;> exact ⟨by decide, by decide⟩

theorem arcHi_memS (a : SubArc) : memS S_E2 (arcHi a) (arcHiIInt a) := by
  cases a <;> unfold memS arcHi arcHiIInt arcIInt <;> exact ⟨by decide, by decide⟩

/-- Tight enclosure of `y²(s) = (1 - s²) / (1 + 2 s²)` using monotonicity in `s²`. -/
def y2_s (I : IInt) : IInt :=
  let s2 := IInt.sqS S_E2 I
  let S : Int := S_E2
  let denLo := S + 2 * s2.hi
  let denHi := S + 2 * s2.lo
  ⟨fdiv ((S - s2.hi) * S) denLo.toNat, cdiv ((S - s2.lo) * S) denHi.toNat⟩

/-- Soundness of `y2_s` whenever `0 ≤ (sqS S_E2 I).lo` and `(sqS S_E2 I).hi ≤ S_E2`. -/
theorem y2_s_mem {s : Q} {I : IInt} (hs : memS S_E2 s I)
    (hlo : 0 ≤ (IInt.sqS S_E2 I).lo) (hhi : (IInt.sqS S_E2 I).hi ≤ S_E2) :
    memS S_E2 ((1 - s * s) / (1 + 2 * (s * s))) (y2_s I) := by
  have hs2 := IInt.sqS_mem S_E2_pos hs
  let s2 := IInt.sqS S_E2 I
  have hS_pos : (0 : Q) < Q.ofInt (S_E2 : Int) := by decide
  have hS_ne : Q.ofInt (S_E2 : Int) ≠ 0 := Q.ne_of_gt hS_pos
  have ht_lo : Q.ofInt s2.lo ≤ (s * s) * Q.ofInt (S_E2 : Int) := hs2.1
  have ht_hi : (s * s) * Q.ofInt (S_E2 : Int) ≤ Q.ofInt s2.hi := hs2.2
  have hs2_le : s2.lo ≤ s2.hi := Q.ofInt_le_iff.mp (Q.le_trans ht_lo ht_hi)
  -- Express (1 - s²)/(1 + 2 s²) * S = (S - t) * S / (S + 2 t) where t = s² * S
  let t := (s * s) * Q.ofInt (S_E2 : Int)
  have ht_nn : 0 ≤ t := Q.le_trans (Q.ofInt_nonneg_iff.mpr hlo) ht_lo
  have hSt_pos : 0 < Q.ofInt (S_E2 : Int) + 2 * t := by
    have h := Q.add_le_add_right (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) ht_nn) (Q.ofInt (S_E2 : Int))
    rw [Q.zero_add, Q.add_comm] at h; exact Q.lt_of_lt_of_le hS_pos h
  have hval : ((1 - s * s) / (1 + 2 * (s * s))) * Q.ofInt (S_E2 : Int) =
      ((Q.ofInt (S_E2 : Int) - t) * Q.ofInt (S_E2 : Int)) / (Q.ofInt (S_E2 : Int) + 2 * t) := by
    have h1 : 1 + 2 * (s * s) ≠ 0 := by
      have h := Q.add_le_add_right (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) (Q.sq_nonneg s)) 1
      rw [Q.zero_add, Q.add_comm] at h; exact Q.ne_of_gt (Q.lt_of_lt_of_le (by decide) h)
    have h2 : Q.ofInt (S_E2 : Int) + 2 * t ≠ 0 := Q.ne_of_gt hSt_pos
    apply Q.mul_right_cancel h2
    rw [Q.div_mul_cancel h2]
    apply Q.mul_right_cancel h1
    have hrel : (Q.ofInt (S_E2 : Int) + 2 * t) = (1 + 2 * (s * s)) * Q.ofInt (S_E2 : Int) := by
      dsimp only [t]; grind
    have hnum : (Q.ofInt (S_E2 : Int) - t) = (1 - s * s) * Q.ofInt (S_E2 : Int) := by
      dsimp only [t]; grind
    rw [hrel, hnum]
    have hcancel : (1 - s * s) / (1 + 2 * (s * s)) * (1 + 2 * (s * s)) = 1 - s * s :=
      Q.div_mul_cancel h1
    have hlhs :
        (1 - s * s) / (1 + 2 * (s * s)) * Q.ofInt (S_E2 : Int) *
          ((1 + 2 * (s * s)) * Q.ofInt (S_E2 : Int)) * (1 + 2 * (s * s)) =
        ((1 - s * s) / (1 + 2 * (s * s)) * (1 + 2 * (s * s))) *
          (Q.ofInt (S_E2 : Int) * Q.ofInt (S_E2 : Int) * (1 + 2 * (s * s))) := by grind
    rw [hlhs, hcancel]; grind
  -- Monotonicity of f(u) = (S - u) * S / (S + 2 u) for u ≥ 0:
  have hmono : ∀ u v : Q, 0 ≤ u → u ≤ v →
      ((Q.ofInt (S_E2 : Int) - v) * Q.ofInt (S_E2 : Int)) / (Q.ofInt (S_E2 : Int) + 2 * v) ≤
      ((Q.ofInt (S_E2 : Int) - u) * Q.ofInt (S_E2 : Int)) / (Q.ofInt (S_E2 : Int) + 2 * u) := by
    intro u v hu huv
    have hdu : 0 < Q.ofInt (S_E2 : Int) + 2 * u := by
      have h := Q.add_le_add_right (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) hu) (Q.ofInt (S_E2 : Int))
      rw [Q.zero_add, Q.add_comm] at h; exact Q.lt_of_lt_of_le hS_pos h
    have hdv : 0 < Q.ofInt (S_E2 : Int) + 2 * v := by
      have h := Q.add_le_add_right (Q.mul_nonneg (by decide : (0 : Q) ≤ 2) (Q.le_trans hu huv)) (Q.ofInt (S_E2 : Int))
      rw [Q.zero_add, Q.add_comm] at h; exact Q.lt_of_lt_of_le hS_pos h
    have hdiff : 0 ≤ ((Q.ofInt (S_E2 : Int) - u) * Q.ofInt (S_E2 : Int)) * (Q.ofInt (S_E2 : Int) + 2 * v) -
        ((Q.ofInt (S_E2 : Int) - v) * Q.ofInt (S_E2 : Int)) * (Q.ofInt (S_E2 : Int) + 2 * u) := by
      have h1 := Q.mul_nonneg (by decide : (0 : Q) ≤ 3 * Q.ofInt (S_E2 : Int) * Q.ofInt (S_E2 : Int))
        (Q.sub_nonneg.mpr huv)
      have heq : 3 * Q.ofInt (S_E2 : Int) * Q.ofInt (S_E2 : Int) * (v - u) =
          ((Q.ofInt (S_E2 : Int) - u) * Q.ofInt (S_E2 : Int)) * (Q.ofInt (S_E2 : Int) + 2 * v) -
          ((Q.ofInt (S_E2 : Int) - v) * Q.ofInt (S_E2 : Int)) * (Q.ofInt (S_E2 : Int) + 2 * u) := by grind
      rw [heq] at h1; exact h1
    have hle := Q.sub_nonneg.mp hdiff
    have hdiv := Q.div_le_div_of_pos_right hle (Q.mul_pos hdu hdv)
    have h1 : ((Q.ofInt (S_E2 : Int) - v) * Q.ofInt (S_E2 : Int)) * (Q.ofInt (S_E2 : Int) + 2 * u) /
        ((Q.ofInt (S_E2 : Int) + 2 * u) * (Q.ofInt (S_E2 : Int) + 2 * v)) =
        ((Q.ofInt (S_E2 : Int) - v) * Q.ofInt (S_E2 : Int)) / (Q.ofInt (S_E2 : Int) + 2 * v) := by
      have hnu := Q.ne_of_gt hdu; have hnv := Q.ne_of_gt hdv
      rw [Q.div_eq_mul_inv, Q.inv_mul_rev hnu hnv, Q.div_eq_mul_inv]
      have hl : (Q.ofInt (S_E2 : Int) - v) * Q.ofInt (S_E2 : Int) * (Q.ofInt (S_E2 : Int) + 2 * u) *
          (Q.inv (Q.ofInt (S_E2 : Int) + 2 * v) * Q.inv (Q.ofInt (S_E2 : Int) + 2 * u)) =
          (Q.ofInt (S_E2 : Int) - v) * Q.ofInt (S_E2 : Int) * Q.inv (Q.ofInt (S_E2 : Int) + 2 * v) *
          ((Q.ofInt (S_E2 : Int) + 2 * u) * Q.inv (Q.ofInt (S_E2 : Int) + 2 * u)) := by grind
      rw [hl, Q.mul_inv_cancel hnu, Q.mul_one]
    have h2 : ((Q.ofInt (S_E2 : Int) - u) * Q.ofInt (S_E2 : Int)) * (Q.ofInt (S_E2 : Int) + 2 * v) /
        ((Q.ofInt (S_E2 : Int) + 2 * u) * (Q.ofInt (S_E2 : Int) + 2 * v)) =
        ((Q.ofInt (S_E2 : Int) - u) * Q.ofInt (S_E2 : Int)) / (Q.ofInt (S_E2 : Int) + 2 * u) := by
      have hnu := Q.ne_of_gt hdu; have hnv := Q.ne_of_gt hdv
      rw [Q.div_eq_mul_inv, Q.inv_mul_rev hnu hnv, Q.div_eq_mul_inv]
      have hr : (Q.ofInt (S_E2 : Int) - u) * Q.ofInt (S_E2 : Int) * (Q.ofInt (S_E2 : Int) + 2 * v) *
          (Q.inv (Q.ofInt (S_E2 : Int) + 2 * v) * Q.inv (Q.ofInt (S_E2 : Int) + 2 * u)) =
          (Q.ofInt (S_E2 : Int) - u) * Q.ofInt (S_E2 : Int) * Q.inv (Q.ofInt (S_E2 : Int) + 2 * u) *
          ((Q.ofInt (S_E2 : Int) + 2 * v) * Q.inv (Q.ofInt (S_E2 : Int) + 2 * v)) := by grind
      rw [hr, Q.mul_inv_cancel hnv, Q.mul_one]
    rw [h1, h2] at hdiv; exact hdiv
  unfold memS y2_s
  dsimp only
  rw [hval]
  have hs2_lo_nn : 0 ≤ s2.lo := hlo
  have hs2_hi_nn : 0 ≤ s2.hi := Int.le_trans hs2_lo_nn hs2_le
  have hS_int_pos : (0 : Int) < (S_E2 : Int) := by decide
  constructor
  · have hden_pos : 0 < ((S_E2 : Int) + 2 * s2.hi).toNat := by omega
    have hden_cast : (((S_E2 : Int) + 2 * s2.hi).toNat : Int) = (S_E2 : Int) + 2 * s2.hi := by omega
    have hf := fdiv_mul_le (((S_E2 : Int) - s2.hi) * (S_E2 : Int)) hden_pos
    rw [hden_cast] at hf
    have hfq : Q.ofInt (fdiv (((S_E2 : Int) - s2.hi) * (S_E2 : Int)) ((S_E2 : Int) + 2 * s2.hi).toNat) *
        (Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.hi) ≤
        (Q.ofInt (S_E2 : Int) - Q.ofInt s2.hi) * Q.ofInt (S_E2 : Int) := by
      have heq1 : Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.hi = Q.ofInt ((S_E2 : Int) + 2 * s2.hi) := by
        rw [Q.ofInt_add, Q.ofInt_mul]; rfl
      have heq2 : (Q.ofInt (S_E2 : Int) - Q.ofInt s2.hi) * Q.ofInt (S_E2 : Int) =
          Q.ofInt (((S_E2 : Int) - s2.hi) * (S_E2 : Int)) := by
        rw [← Q.ofInt_sub, ← Q.ofInt_mul]
      rw [heq1, heq2, ← Q.ofInt_mul]; exact Q.ofInt_le_iff.mpr hf
    have hd_pos : 0 < Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.hi := by
      have h1 : Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.hi = Q.ofInt ((S_E2 : Int) + 2 * s2.hi) := by
        rw [Q.ofInt_add, Q.ofInt_mul]; rfl
      rw [h1]; exact Q.ofInt_pos_iff.mpr (by omega)
    have hdiv := Q.div_le_div_of_pos_right hfq hd_pos
    rw [Q.mul_div_cancel (Q.ne_of_gt hd_pos)] at hdiv
    exact Q.le_trans hdiv (hmono t (Q.ofInt s2.hi) ht_nn ht_hi)
  · have hden_pos : 0 < ((S_E2 : Int) + 2 * s2.lo).toNat := by omega
    have hden_cast : (((S_E2 : Int) + 2 * s2.lo).toNat : Int) = (S_E2 : Int) + 2 * s2.lo := by omega
    have hc := le_cdiv_mul (((S_E2 : Int) - s2.lo) * (S_E2 : Int)) hden_pos
    rw [hden_cast] at hc
    have hcq : (Q.ofInt (S_E2 : Int) - Q.ofInt s2.lo) * Q.ofInt (S_E2 : Int) ≤
        Q.ofInt (cdiv (((S_E2 : Int) - s2.lo) * (S_E2 : Int)) ((S_E2 : Int) + 2 * s2.lo).toNat) *
        (Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.lo) := by
      have heq1 : Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.lo = Q.ofInt ((S_E2 : Int) + 2 * s2.lo) := by
        rw [Q.ofInt_add, Q.ofInt_mul]; rfl
      have heq2 : (Q.ofInt (S_E2 : Int) - Q.ofInt s2.lo) * Q.ofInt (S_E2 : Int) =
          Q.ofInt (((S_E2 : Int) - s2.lo) * (S_E2 : Int)) := by
        rw [← Q.ofInt_sub, ← Q.ofInt_mul]
      rw [heq1, heq2, ← Q.ofInt_mul]; exact Q.ofInt_le_iff.mpr hc
    have hd_pos : 0 < Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.lo := by
      have h1 : Q.ofInt (S_E2 : Int) + 2 * Q.ofInt s2.lo = Q.ofInt ((S_E2 : Int) + 2 * s2.lo) := by
        rw [Q.ofInt_add, Q.ofInt_mul]; rfl
      rw [h1]; exact Q.ofInt_pos_iff.mpr (by omega)
    have hdiv := Q.div_le_div_of_pos_right hcq hd_pos
    rw [Q.mul_div_cancel (Q.ne_of_gt hd_pos)] at hdiv
    exact Q.le_trans (hmono (Q.ofInt s2.lo) t (Q.ofInt_nonneg_iff.mpr hlo) ht_lo) hdiv

/-- Scaled interval enclosure of `y(s) = √((1 - s²)/(1 + 2 s²))`. -/
def y_s (I : IInt) : IInt := IInt.sqrtS S_E2 (y2_s I)

/-- Scaled interval enclosure of `y'(s) = -3 s / (y (1 + 2 s²)²)`. -/
def dy_s (I : IInt) : IInt :=
  let y := y_s I
  let s2 := IInt.sqS S_E2 I
  let op := IInt.addS (IInt.constS S_E2 1) (IInt.scaleNatS 2 s2)
  let den := IInt.mulS S_E2 y (IInt.sqS S_E2 op)
  IInt.divS S_E2 (IInt.negS (IInt.scaleNatS 3 I)) den

/-- Scaled interval enclosure of `q_c(s)`. -/
def q_cap_s (c : Fin 4) (I : IInt) : IInt × IInt :=
  let y := y_s I
  match c.val with
  | 0 => (I, y)
  | 1 => (y, IInt.negS I)
  | 2 => (IInt.negS I, IInt.negS y)
  | _ => (IInt.negS y, I)

/-- Scaled interval enclosure of `t_c(s)`. -/
def t_cap_s (c : Fin 4) (I : IInt) : IInt × IInt :=
  let yp := dy_s I
  match c.val with
  | 0 => (IInt.constS S_E2 1, yp)
  | 1 => (yp, IInt.constS S_E2 (-1))
  | 2 => (IInt.constS S_E2 (-1), IInt.negS yp)
  | _ => (IInt.negS yp, IInt.constS S_E2 1)

/-- Exact variational derivative `∂L/∂s_j` given boundary points `qi, qj, qk`, tangent `tj`, and
chord lengths `L1, L2`. -/
def dL_ds_exact (qi qj qk tj : Q × Q) (L1 L2 : Q) : Q :=
  ((qj.1 - qi.1) / L1 + (qj.1 - qk.1) / L2) * tj.1 +
  ((qj.2 - qi.2) / L1 + (qj.2 - qk.2) / L2) * tj.2

/-- Exact `E₂(1)` tangent slope `y'(s) = -3 s / (y (1 + 2 s²)²)`. -/
def dy_exact (s y : Q) : Q :=
  (-(3 * s)) / (y * ((1 + 2 * (s * s)) * (1 + 2 * (s * s))))

/-- Scaled interval enclosure of `dL_ds` on box `(si, sj, sk)` with checked side conditions. -/
def dL_ds_s (i : Fin 4) (si : IInt) (j : Fin 4) (sj : IInt) (k : Fin 4) (sk : IInt) : IInt × Bool :=
  let s2i := IInt.sqS S_E2 si
  let s2j := IInt.sqS S_E2 sj
  let s2k := IInt.sqS S_E2 sk
  let y2i := y2_s si
  let y2j := y2_s sj
  let y2k := y2_s sk
  let opj := IInt.addS (IInt.constS S_E2 1) (IInt.scaleNatS 2 s2j)
  let denj := IInt.mulS S_E2 (y_s sj) (IInt.sqS S_E2 opj)
  let qi := q_cap_s i si
  let qj := q_cap_s j sj
  let qk := q_cap_s k sk
  let tj := t_cap_s j sj
  let v1x := IInt.subS qj.1 qi.1
  let v1y := IInt.subS qj.2 qi.2
  let v2x := IInt.subS qj.1 qk.1
  let v2y := IInt.subS qj.2 qk.2
  let d1sq := IInt.addS (IInt.sqS S_E2 v1x) (IInt.sqS S_E2 v1y)
  let d2sq := IInt.addS (IInt.sqS S_E2 v2x) (IInt.sqS S_E2 v2y)
  let L1 := IInt.sqrtS S_E2 d1sq
  let L2 := IInt.sqrtS S_E2 d2sq
  let termX := IInt.mulS S_E2 (IInt.addS (IInt.divS S_E2 v1x L1) (IInt.divS S_E2 v2x L2)) tj.1
  let termY := IInt.mulS S_E2 (IInt.addS (IInt.divS S_E2 v1y L1) (IInt.divS S_E2 v2y L2)) tj.2
  let ok :=
    decide (0 ≤ s2i.lo) && decide (s2i.hi ≤ S_E2) && decide (0 ≤ y2i.lo) &&
    decide (0 ≤ s2j.lo) && decide (s2j.hi ≤ S_E2) && decide (0 ≤ y2j.lo) &&
    decide (0 ≤ s2k.lo) && decide (s2k.hi ≤ S_E2) && decide (0 ≤ y2k.lo) &&
    decide (0 < denj.lo) &&
    decide (0 ≤ d1sq.lo) && decide (0 < L1.lo) &&
    decide (0 ≤ d2sq.lo) && decide (0 < L2.lo)
  (IInt.addS termX termY, ok)

private theorem q_cap_s_mem (c : Fin 4) {s y : Q} {I : IInt}
    (hs : memS S_E2 s I) (hy0 : 0 ≤ y) (hy2 : y * y = (1 - s * s) / (1 + 2 * (s * s)))
    (hlo : 0 ≤ (IInt.sqS S_E2 I).lo) (hhi : (IInt.sqS S_E2 I).hi ≤ S_E2)
    (hy2lo : 0 ≤ (y2_s I).lo) :
    memS S_E2 (capPt c s y).1 (q_cap_s c I).1 ∧ memS S_E2 (capPt c s y).2 (q_cap_s c I).2 := by
  have hy_mem : memS S_E2 y (y_s I) :=
    IInt.sqrtS_mem S_E2_pos hy2lo hy0 hy2 (y2_s_mem hs hlo hhi)
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨hs, hy_mem⟩
  | 1, _ => exact ⟨hy_mem, IInt.negS_mem hs⟩
  | 2, _ => exact ⟨IInt.negS_mem hs, IInt.negS_mem hy_mem⟩
  | 3, _ => exact ⟨IInt.negS_mem hy_mem, hs⟩

private theorem t_cap_s_mem (c : Fin 4) {s y : Q} {I : IInt}
    (hs : memS S_E2 s I) (hy0 : 0 ≤ y) (hy2 : y * y = (1 - s * s) / (1 + 2 * (s * s)))
    (hlo : 0 ≤ (IInt.sqS S_E2 I).lo) (hhi : (IInt.sqS S_E2 I).hi ≤ S_E2)
    (hy2lo : 0 ≤ (y2_s I).lo)
    (hden : 0 < (IInt.mulS S_E2 (y_s I) (IInt.sqS S_E2 (IInt.addS (IInt.constS S_E2 1)
      (IInt.scaleNatS 2 (IInt.sqS S_E2 I))))).lo) :
    memS S_E2 (capTan c (dy_exact s y)).1 (t_cap_s c I).1 ∧
    memS S_E2 (capTan c (dy_exact s y)).2 (t_cap_s c I).2 := by
  have hy_mem : memS S_E2 y (y_s I) :=
    IInt.sqrtS_mem S_E2_pos hy2lo hy0 hy2 (y2_s_mem hs hlo hhi)
  have hs2_mem := IInt.sqS_mem S_E2_pos hs
  have hop_mem : memS S_E2 (1 + 2 * (s * s))
      (IInt.addS (IInt.constS S_E2 1) (IInt.scaleNatS 2 (IInt.sqS S_E2 I))) :=
    IInt.addS_mem (IInt.constS_mem 1) (IInt.scaleNatS_mem 2 hs2_mem)
  have hden_mem := IInt.mulS_mem S_E2_pos hy_mem (IInt.sqS_mem S_E2_pos hop_mem)
  have hnum_mem : memS S_E2 (-(3 * s)) (IInt.negS (IInt.scaleNatS 3 I)) :=
    IInt.negS_mem (IInt.scaleNatS_mem 3 hs)
  have hyp_mem : memS S_E2 (dy_exact s y) (dy_s I) :=
    IInt.divS_mem S_E2_pos hden hnum_mem hden_mem
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact ⟨IInt.constS_mem 1, hyp_mem⟩
  | 1, _ => exact ⟨hyp_mem, IInt.constS_mem (-1)⟩
  | 2, _ => exact ⟨IInt.constS_mem (-1), IInt.negS_mem hyp_mem⟩
  | 3, _ => exact ⟨IInt.negS_mem hyp_mem, IInt.constS_mem 1⟩

/-- Soundness of `dL_ds_s`: whenever the side-condition flag is `true`, `dL_ds_exact` lies in the
computed scaled integer interval. -/
theorem dL_ds_s_sound
    {i j k : Fin 4} {si sj sk : IInt}
    {s_i y_i s_j y_j s_k y_k L1 L2 : Q}
    (hsi : memS S_E2 s_i si) (hsj : memS S_E2 s_j sj) (hsk : memS S_E2 s_k sk)
    (hyi0 : 0 ≤ y_i) (hyi2 : y_i * y_i = (1 - s_i * s_i) / (1 + 2 * (s_i * s_i)))
    (hyj0 : 0 ≤ y_j) (hyj2 : y_j * y_j = (1 - s_j * s_j) / (1 + 2 * (s_j * s_j)))
    (hyk0 : 0 ≤ y_k) (hyk2 : y_k * y_k = (1 - s_k * s_k) / (1 + 2 * (s_k * s_k)))
    (hL10 : 0 ≤ L1)
    (hL12 : L1 * L1 = ((capPt j s_j y_j).1 - (capPt i s_i y_i).1) * ((capPt j s_j y_j).1 - (capPt i s_i y_i).1) +
                      ((capPt j s_j y_j).2 - (capPt i s_i y_i).2) * ((capPt j s_j y_j).2 - (capPt i s_i y_i).2))
    (hL20 : 0 ≤ L2)
    (hL22 : L2 * L2 = ((capPt j s_j y_j).1 - (capPt k s_k y_k).1) * ((capPt j s_j y_j).1 - (capPt k s_k y_k).1) +
                      ((capPt j s_j y_j).2 - (capPt k s_k y_k).2) * ((capPt j s_j y_j).2 - (capPt k s_k y_k).2))
    (hok : (dL_ds_s i si j sj k sk).2 = true) :
    memS S_E2 (dL_ds_exact (capPt i s_i y_i) (capPt j s_j y_j) (capPt k s_k y_k)
      (capTan j (dy_exact s_j y_j)) L1 L2) (dL_ds_s i si j sj k sk).1 := by
  unfold dL_ds_s at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs2i_lo, hs2i_hi⟩, hy2i_lo⟩, hs2j_lo⟩, hs2j_hi⟩, hy2j_lo⟩,
    hs2k_lo⟩, hs2k_hi⟩, hy2k_lo⟩, hdenj⟩, hd1_lo⟩, hL1_lo⟩, hd2_lo⟩, hL2_lo⟩
  have hqi := q_cap_s_mem i hsi hyi0 hyi2 hs2i_lo hs2i_hi hy2i_lo
  have hqj := q_cap_s_mem j hsj hyj0 hyj2 hs2j_lo hs2j_hi hy2j_lo
  have hqk := q_cap_s_mem k hsk hyk0 hyk2 hs2k_lo hs2k_hi hy2k_lo
  have htj := t_cap_s_mem j hsj hyj0 hyj2 hs2j_lo hs2j_hi hy2j_lo hdenj
  have hv1x := IInt.subS_mem hqj.1 hqi.1
  have hv1y := IInt.subS_mem hqj.2 hqi.2
  have hv2x := IInt.subS_mem hqj.1 hqk.1
  have hv2y := IInt.subS_mem hqj.2 hqk.2
  have hd1 := IInt.addS_mem (IInt.sqS_mem S_E2_pos hv1x) (IInt.sqS_mem S_E2_pos hv1y)
  have hd2 := IInt.addS_mem (IInt.sqS_mem S_E2_pos hv2x) (IInt.sqS_mem S_E2_pos hv2y)
  have hL1 := IInt.sqrtS_mem S_E2_pos hd1_lo hL10 hL12 hd1
  have hL2 := IInt.sqrtS_mem S_E2_pos hd2_lo hL20 hL22 hd2
  have htx := IInt.mulS_mem S_E2_pos
    (IInt.addS_mem (IInt.divS_mem S_E2_pos hL1_lo hv1x hL1) (IInt.divS_mem S_E2_pos hL2_lo hv2x hL2))
    htj.1
  have hty := IInt.mulS_mem S_E2_pos
    (IInt.addS_mem (IInt.divS_mem S_E2_pos hL1_lo hv1y hL1) (IInt.divS_mem S_E2_pos hL2_lo hv2y hL2))
    htj.2
  exact IInt.addS_mem htx hty

-- ============================================================================
-- 3. Certification of ALL 25 Canonical Variational Triples (m = 2, 100 boxes)
-- ============================================================================

/-- Canonical triple `(rel_in, si, sj, k, sk)` centered on Cap 0 (`j = 0`). -/
structure CanonTriple where
  relIn : Fin 4
  si : SubArc
  sj : SubArc
  kOut : Fin 4
  sk : SubArc
  deriving DecidableEq

/-- The exact 25 canonical triples of the 52-state pruned SFT $\Sigma_A$ on $E_2(1)$. -/
def canonicalTriples25 : List CanonTriple := [
  ⟨⟨1, by decide⟩, .C, .C, ⟨3, by decide⟩, .C⟩,
  ⟨⟨1, by decide⟩, .C, .C, ⟨3, by decide⟩, .L⟩,
  ⟨⟨1, by decide⟩, .C, .L, ⟨2, by decide⟩, .C⟩,
  ⟨⟨1, by decide⟩, .C, .L, ⟨2, by decide⟩, .R⟩,
  ⟨⟨1, by decide⟩, .R, .C, ⟨3, by decide⟩, .C⟩,
  ⟨⟨1, by decide⟩, .R, .C, ⟨3, by decide⟩, .L⟩,
  ⟨⟨2, by decide⟩, .C, .C, ⟨2, by decide⟩, .C⟩,
  ⟨⟨2, by decide⟩, .C, .C, ⟨2, by decide⟩, .L⟩,
  ⟨⟨2, by decide⟩, .C, .C, ⟨2, by decide⟩, .R⟩,
  ⟨⟨2, by decide⟩, .C, .L, ⟨1, by decide⟩, .C⟩,
  ⟨⟨2, by decide⟩, .C, .R, ⟨3, by decide⟩, .C⟩,
  ⟨⟨2, by decide⟩, .L, .C, ⟨2, by decide⟩, .C⟩,
  ⟨⟨2, by decide⟩, .L, .C, ⟨2, by decide⟩, .L⟩,
  ⟨⟨2, by decide⟩, .L, .C, ⟨2, by decide⟩, .R⟩,
  ⟨⟨2, by decide⟩, .L, .R, ⟨3, by decide⟩, .C⟩,
  ⟨⟨2, by decide⟩, .R, .C, ⟨2, by decide⟩, .C⟩,
  ⟨⟨2, by decide⟩, .R, .C, ⟨2, by decide⟩, .L⟩,
  ⟨⟨2, by decide⟩, .R, .C, ⟨2, by decide⟩, .R⟩,
  ⟨⟨2, by decide⟩, .R, .L, ⟨1, by decide⟩, .C⟩,
  ⟨⟨3, by decide⟩, .C, .C, ⟨1, by decide⟩, .C⟩,
  ⟨⟨3, by decide⟩, .C, .C, ⟨1, by decide⟩, .R⟩,
  ⟨⟨3, by decide⟩, .C, .R, ⟨2, by decide⟩, .C⟩,
  ⟨⟨3, by decide⟩, .C, .R, ⟨2, by decide⟩, .L⟩,
  ⟨⟨3, by decide⟩, .L, .C, ⟨1, by decide⟩, .C⟩,
  ⟨⟨3, by decide⟩, .L, .C, ⟨1, by decide⟩, .R⟩
]

/-- Check one canonical triple across all `2 × 2 = 4` sub-boxes at both endpoints of `sj`. -/
def checkTripleVar (t : CanonTriple) : Bool :=
  let subsI := IInt.subdivideS (arcIInt t.si) 2
  let subsK := IInt.subdivideS (arcIInt t.sk) 2
  let cap0 : Fin 4 := ⟨0, by decide⟩
  subsI.all fun bI =>
    subsK.all fun bK =>
      let resL := dL_ds_s t.relIn bI cap0 (arcLoIInt t.sj) t.kOut bK
      let resR := dL_ds_s t.relIn bI cap0 (arcHiIInt t.sj) t.kOut bK
      resL.2 && decide (0 < resL.1.lo) && resR.2 && decide (resR.1.hi < 0)

/-- Kernel-verified Boolean certificate for all 25 canonical triples (100 boxes, zero `native_decide`!). -/
private theorem all_25_triples_check : canonicalTriples25.all checkTripleVar = true := by
  decide

private theorem arcIInt_div2 (a : SubArc) :
    (((arcIInt a).hi - (arcIInt a).lo) / (2 : Int)) * (2 : Int) = (arcIInt a).hi - (arcIInt a).lo := by
  cases a <;> decide

/-- **Theorem 2 (Exact Zero-Sqrt Variational Certification of ALL 25 Canonical Triples on $E_2(1)$):**
For every canonical triple `t ∈ canonicalTriples25` and every pair of points `s_i ∈ arc t.si`,
`s_k ∈ arc t.sk` on $E_2(1)$:
1. At the left endpoint `a_j = arcLo t.sj`: `0 < dL_ds_exact ...` (strictly inward-increasing),
2. At the right endpoint `b_j = arcHi t.sj`: `dL_ds_exact ... < 0` (strictly inward-decreasing). -/
theorem variational_25_triples_certified
    (t : CanonTriple) (ht : t ∈ canonicalTriples25)
    {s_i y_i s_k y_k : Q}
    (hsi : inSubArc t.si s_i) (hsk : inSubArc t.sk s_k)
    (hyi0 : 0 ≤ y_i) (hyi2 : y_i * y_i = (1 - s_i * s_i) / (1 + 2 * (s_i * s_i)))
    (hyk0 : 0 ≤ y_k) (hyk2 : y_k * y_k = (1 - s_k * s_k) / (1 + 2 * (s_k * s_k))) :
    (∀ {y_a L1 L2 : Q},
      0 ≤ y_a → y_a * y_a = (1 - arcLo t.sj * arcLo t.sj) / (1 + 2 * (arcLo t.sj * arcLo t.sj)) →
      0 ≤ L1 →
      L1 * L1 = ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).1 - (capPt t.relIn s_i y_i).1) *
                ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).1 - (capPt t.relIn s_i y_i).1) +
                ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).2 - (capPt t.relIn s_i y_i).2) *
                ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).2 - (capPt t.relIn s_i y_i).2) →
      0 ≤ L2 →
      L2 * L2 = ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).1 - (capPt t.kOut s_k y_k).1) *
                ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).1 - (capPt t.kOut s_k y_k).1) +
                ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).2 - (capPt t.kOut s_k y_k).2) *
                ((capPt ⟨0, by decide⟩ (arcLo t.sj) y_a).2 - (capPt t.kOut s_k y_k).2) →
      0 < dL_ds_exact (capPt t.relIn s_i y_i) (capPt ⟨0, by decide⟩ (arcLo t.sj) y_a)
            (capPt t.kOut s_k y_k) (capTan ⟨0, by decide⟩ (dy_exact (arcLo t.sj) y_a)) L1 L2) ∧
    (∀ {y_b L1 L2 : Q},
      0 ≤ y_b → y_b * y_b = (1 - arcHi t.sj * arcHi t.sj) / (1 + 2 * (arcHi t.sj * arcHi t.sj)) →
      0 ≤ L1 →
      L1 * L1 = ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).1 - (capPt t.relIn s_i y_i).1) *
                ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).1 - (capPt t.relIn s_i y_i).1) +
                ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).2 - (capPt t.relIn s_i y_i).2) *
                ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).2 - (capPt t.relIn s_i y_i).2) →
      0 ≤ L2 →
      L2 * L2 = ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).1 - (capPt t.kOut s_k y_k).1) *
                ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).1 - (capPt t.kOut s_k y_k).1) +
                ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).2 - (capPt t.kOut s_k y_k).2) *
                ((capPt ⟨0, by decide⟩ (arcHi t.sj) y_b).2 - (capPt t.kOut s_k y_k).2) →
      dL_ds_exact (capPt t.relIn s_i y_i) (capPt ⟨0, by decide⟩ (arcHi t.sj) y_b)
        (capPt t.kOut s_k y_k) (capTan ⟨0, by decide⟩ (dy_exact (arcHi t.sj) y_b)) L1 L2 < 0) := by
  have hchk : checkTripleVar t = true := List.all_eq_true.mp all_25_triples_check t ht
  rcases IInt.subdivideS_mem (by decide) (arcIInt_div2 t.si) (inSubArc_to_memS hsi) with ⟨bI, hbI, hsi_b⟩
  rcases IInt.subdivideS_mem (by decide) (arcIInt_div2 t.sk) (inSubArc_to_memS hsk) with ⟨bK, hbK, hsk_b⟩
  unfold checkTripleVar at hchk
  have hbox := List.all_eq_true.mp (List.all_eq_true.mp hchk bI hbI) bK hbK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox
  rcases hbox with ⟨⟨⟨hokL, hposL⟩, hokR⟩, hnegR⟩
  constructor
  · intro y_a L1 L2 hya0 hya2 hL10 hL12 hL20 hL22
    have hmem := dL_ds_s_sound hsi_b (arcLo_memS t.sj) hsk_b hyi0 hyi2 hya0 hya2 hyk0 hyk2
      hL10 hL12 hL20 hL22 hokL
    exact IInt.memS_pos S_E2_pos hposL hmem
  · intro y_b L1 L2 hyb0 hyb2 hL10 hL12 hL20 hL22
    have hmem := dL_ds_s_sound hsi_b (arcHi_memS t.sj) hsk_b hyi0 hyi2 hyb0 hyb2 hyk0 hyk2
      hL10 hL12 hL20 hL22 hokR
    exact IInt.memS_neg S_E2_pos hnegR hmem

-- ============================================================================
-- 4. Exact Algebraic Wojtkowski Quadratic Form Expansion Lemma (Reusing Mat2Q)
-- ============================================================================

/-- Wojtkowski quadratic form `Q_c(w, u) = u * (c * w - u)`. -/
def wojtQuad (c w u : Q) : Q := u * (c * w - u)

/-- Strict pre-reflection Wojtkowski cone `0 < u ∧ 2 * u ≤ c * w`. -/
def inStrictWojtCone (c w u : Q) : Prop :=
  0 < u ∧ 2 * u ≤ c * w

/-- One bounce-plus-flight wavefront step `F(L) * R(c1)` reusing `Billiards.Stadia.Mat2Q`. -/
def wojtStep (c1 L : Q) : Mat2Q :=
  (Mat2Q.flightMat L).mul (Mat2Q.reflMat c1)

/-- Action of `Mat2Q` on a 2D wavefront vector `(w, u)`. -/
def applyM2 (M : Mat2Q) (v : Q × Q) : Q × Q :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- **Theorem 4(a) (Exact Algebraic Wojtkowski Quadratic Form Expansion Lemma):**
For optical powers `c1, c2 > 0`, chord length `L > 2/c1 + 2/c2`, and any wavefront vector
`(w, u)` in `inStrictWojtCone c1 w u`:
1. Strict cone invariance: `(w', u') = applyM2 (wojtStep c1 L) (w, u)` satisfies `inStrictWojtCone c2 w' u'`,
2. Positivity: `0 < wojtQuad c1 w u`,
3. Exact expansion inequality:
   `(1 + c2 * (L - 2 / c1 - 2 / c2)) * wojtQuad c1 w u ≤ wojtQuad c2 w' u'`. -/
theorem wojtkowski_quad_expansion_lemma (c1 c2 L w u : Q)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hL : 2 / c1 + 2 / c2 < L)
    (hcone : inStrictWojtCone c1 w u) :
    let v' := applyM2 (wojtStep c1 L) (w, u)
    inStrictWojtCone c2 v'.1 v'.2 ∧
    0 < wojtQuad c1 w u ∧
    (1 + c2 * (L - 2 / c1 - 2 / c2)) * wojtQuad c1 w u ≤ wojtQuad c2 v'.1 v'.2 := by
  intro v'
  rcases hcone with ⟨hu_pos, h2u⟩
  have hc1_ne : c1 ≠ 0 := Q.ne_of_gt hc1
  have hc2_ne : c2 ≠ 0 := Q.ne_of_gt hc2
  have hv1 : v'.1 = (c1 * L - 1) * w - L * u := by
    dsimp only [v', applyM2, wojtStep, Mat2Q.flightMat, Mat2Q.reflMat, Mat2Q.mul]; grind
  have hv2 : v'.2 = c1 * w - u := by
    dsimp only [v', applyM2, wojtStep, Mat2Q.flightMat, Mat2Q.reflMat, Mat2Q.mul]; grind
  -- Let y = c1 * w - u = v'.2; since 2*u ≤ c1*w, we have u ≤ y and 0 < y
  have huy : u ≤ v'.2 := by
    rw [hv2]
    have h := Q.sub_nonneg.mpr h2u
    have heq : c1 * w - 2 * u = (c1 * w - u) - u := by grind
    rw [heq] at h; exact Q.sub_nonneg.mp h
  have hy_pos : 0 < v'.2 := Q.lt_of_lt_of_le hu_pos huy
  have hQ1_pos : 0 < wojtQuad c1 w u := by
    unfold wojtQuad; rw [← hv2]; exact Q.mul_pos hu_pos hy_pos
  have hmargin_pos : 0 < L - 2 / c1 - 2 / c2 := by
    have h := Q.sub_pos.mpr hL
    have heq : L - (2 / c1 + 2 / c2) = L - 2 / c1 - 2 / c2 := by grind
    rw [heq] at h; exact h
  -- Key algebraic identity for cone invariance:
  -- c2 * v'.1 - 2 * v'.2 = c2 * (L - 2/c1 - 2/c2) * v'.2 + (c2 / c1) * (v'.2 - u)
  have hcone_diff : c2 * v'.1 - 2 * v'.2 =
      c2 * (L - 2 / c1 - 2 / c2) * v'.2 + (c2 / c1) * (v'.2 - u) := by
    rw [hv1, hv2]; grind
  have hcone2 : 2 * v'.2 ≤ c2 * v'.1 := by
    apply Q.sub_nonneg.mp
    rw [hcone_diff]
    exact Q.add_nonneg
      (Q.le_of_lt (Q.mul_pos (Q.mul_pos hc2 hmargin_pos) hy_pos))
      (Q.mul_nonneg (Q.le_of_lt (Q.div_pos_of_pos hc2 hc1)) (Q.sub_nonneg.mpr huy))
  -- Key algebraic identity for quadratic form expansion:
  -- wojtQuad c2 v'.1 v'.2 - (1 + c2 * (L - 2/c1 - 2/c2)) * wojtQuad c1 w u
  --   = v'.2 * (v'.2 - u) * (1 + c2 * (L - 2/c1 - 2/c2) + c2 / c1)
  have hquad_diff :
      wojtQuad c2 v'.1 v'.2 - (1 + c2 * (L - 2 / c1 - 2 / c2)) * wojtQuad c1 w u =
      v'.2 * (v'.2 - u) * (1 + c2 * (L - 2 / c1 - 2 / c2) + c2 / c1) := by
    unfold wojtQuad; rw [hv1, hv2]; grind
  have hexp : (1 + c2 * (L - 2 / c1 - 2 / c2)) * wojtQuad c1 w u ≤ wojtQuad c2 v'.1 v'.2 := by
    apply Q.sub_nonneg.mp
    rw [hquad_diff]
    have hfac : 0 < 1 + c2 * (L - 2 / c1 - 2 / c2) + c2 / c1 := by
      have h1 := Q.add_pos (by decide : (0 : Q) < 1) (Q.mul_pos hc2 hmargin_pos)
      exact Q.add_pos h1 (Q.div_pos_of_pos hc2 hc1)
    exact Q.mul_nonneg (Q.mul_nonneg (Q.le_of_lt hy_pos) (Q.sub_nonneg.mpr huy)) (Q.le_of_lt hfac)
  exact ⟨⟨hy_pos, hcone2⟩, hQ1_pos, hexp⟩

-- ============================================================================
-- 5. Exact Scaled-Integer Certification of ALL 13 Wojtkowski Edge Types (m = 8)
-- ============================================================================

/-- Exact algebraic curvature `κ(s) = ((3 - 12 s² + 18 s⁴)/(1 + 2 s²)) / (g² * g)` on $E_2(1)$
given `g ≥ 0` with `g² = 9 s² / (1 + 2 s²)² + (1 - s²)(1 + 2 s²)`. -/
def g2_exact (s : Q) : Q :=
  (9 * (s * s)) / ((1 + 2 * (s * s)) * (1 + 2 * (s * s))) + (1 - s * s) * (1 + 2 * (s * s))

def kappa_exact (s g : Q) : Q :=
  ((3 - 12 * (s * s) + 18 * ((s * s) * (s * s))) / (1 + 2 * (s * s))) / (g2_exact s * g)

/-- Exact inward unit normal `n_c(s) = (t_y, -t_x) / √(t_x² + t_y²)` given `tNorm ≥ 0`. -/
def nIn_exact (c : Fin 4) (yp tNorm : Q) : Q × Q :=
  let t := capTan c yp
  (t.2 / tNorm, (-t.1) / tNorm)

/-- Precomputed per-sub-box geometric data `(q, n_in, kappa, side_ok)` for fast `m = 8` certification. -/
structure BoxGeom where
  qx : IInt
  qy : IInt
  nx : IInt
  ny : IInt
  kap : IInt
  ok : Bool

/-- Compute scaled interval enclosures of `(q_c(s), n_in_c(s), κ(s))` on sub-box `I`. -/
def boxGeom_s (c : Fin 4) (I : IInt) : BoxGeom :=
  let s2 := IInt.sqS S_E2 I
  let y2 := y2_s I
  let op := IInt.addS (IInt.constS S_E2 1) (IInt.scaleNatS 2 s2)
  let op2 := IInt.sqS S_E2 op
  let denDy := IInt.mulS S_E2 (y_s I) op2
  let q := q_cap_s c I
  let t := t_cap_s c I
  let nxRaw := t.2
  let nyRaw := IInt.negS t.1
  let tSq := IInt.addS (IInt.sqS S_E2 nxRaw) (IInt.sqS S_E2 nyRaw)
  let tNorm := IInt.sqrtS S_E2 tSq
  let nx := IInt.divS S_E2 nxRaw tNorm
  let ny := IInt.divS S_E2 nyRaw tNorm
  -- Curvature κ(s)
  let s4 := IInt.sqS S_E2 s2
  let kTop := IInt.addS (IInt.subS (IInt.constS S_E2 3) (IInt.scaleNatS 12 s2)) (IInt.scaleNatS 18 s4)
  let kNum := IInt.divS S_E2 kTop op
  let g2 := IInt.addS (IInt.divS S_E2 (IInt.scaleNatS 9 s2) op2)
    (IInt.mulS S_E2 (IInt.subS (IInt.constS S_E2 1) s2) op)
  let g := IInt.sqrtS S_E2 g2
  let g3 := IInt.mulS S_E2 g2 g
  let kap := IInt.divS S_E2 kNum g3
  let ok :=
    decide (0 ≤ s2.lo) && decide (s2.hi ≤ S_E2) && decide (0 ≤ y2.lo) &&
    decide (0 < op.lo) && decide (0 < op2.lo) && decide (0 < denDy.lo) &&
    decide (0 ≤ tSq.lo) && decide (0 < tNorm.lo) &&
    decide (0 ≤ g2.lo) && decide (0 < g3.lo) && decide (0 < kap.lo)
  ⟨q.1, q.2, nx, ny, kap, ok⟩

/-- Soundness of `boxGeom_s`. -/
theorem boxGeom_s_sound {c : Fin 4} {I : IInt} {s y tNorm g : Q}
    (hs : memS S_E2 s I)
    (hy0 : 0 ≤ y) (hy2 : y * y = (1 - s * s) / (1 + 2 * (s * s)))
    (ht0 : 0 ≤ tNorm)
    (ht2 : tNorm * tNorm = (capTan c (dy_exact s y)).2 * (capTan c (dy_exact s y)).2 +
                           (-(capTan c (dy_exact s y)).1) * (-(capTan c (dy_exact s y)).1))
    (hg0 : 0 ≤ g) (hg2 : g * g = g2_exact s)
    (hok : (boxGeom_s c I).ok = true) :
    memS S_E2 (capPt c s y).1 (boxGeom_s c I).qx ∧
    memS S_E2 (capPt c s y).2 (boxGeom_s c I).qy ∧
    memS S_E2 (nIn_exact c (dy_exact s y) tNorm).1 (boxGeom_s c I).nx ∧
    memS S_E2 (nIn_exact c (dy_exact s y) tNorm).2 (boxGeom_s c I).ny ∧
    memS S_E2 (kappa_exact s g) (boxGeom_s c I).kap ∧
    0 < (boxGeom_s c I).kap.lo := by
  unfold boxGeom_s at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs2_lo, hs2_hi⟩, hy2_lo⟩, hop_lo⟩, hop2_lo⟩, hdenDy⟩,
    htSq_lo⟩, htNorm_lo⟩, hg2_lo⟩, hg3_lo⟩, hkap_lo⟩
  have hq := q_cap_s_mem c hs hy0 hy2 hs2_lo hs2_hi hy2_lo
  have ht := t_cap_s_mem c hs hy0 hy2 hs2_lo hs2_hi hy2_lo hdenDy
  have hnxR := ht.2
  have hnyR := IInt.negS_mem ht.1
  have htSq := IInt.addS_mem (IInt.sqS_mem S_E2_pos hnxR) (IInt.sqS_mem S_E2_pos hnyR)
  have htNorm := IInt.sqrtS_mem S_E2_pos htSq_lo ht0 ht2 htSq
  have hnx := IInt.divS_mem S_E2_pos htNorm_lo hnxR htNorm
  have hny := IInt.divS_mem S_E2_pos htNorm_lo hnyR htNorm
  have hs2 := IInt.sqS_mem S_E2_pos hs
  have hop := IInt.addS_mem (IInt.constS_mem 1) (IInt.scaleNatS_mem 2 hs2)
  have hop2 := IInt.sqS_mem S_E2_pos hop
  have hs4 := IInt.sqS_mem S_E2_pos hs2
  have hkTop := IInt.addS_mem (IInt.subS_mem (IInt.constS_mem 3) (IInt.scaleNatS_mem 12 hs2))
    (IInt.scaleNatS_mem 18 hs4)
  have hkNum := IInt.divS_mem S_E2_pos hop_lo hkTop hop
  have hg2_m : memS S_E2 (g2_exact s)
      (IInt.addS (IInt.divS S_E2 (IInt.scaleNatS 9 (IInt.sqS S_E2 I))
        (IInt.sqS S_E2 (IInt.addS (IInt.constS S_E2 1) (IInt.scaleNatS 2 (IInt.sqS S_E2 I)))))
        (IInt.mulS S_E2 (IInt.subS (IInt.constS S_E2 1) (IInt.sqS S_E2 I))
          (IInt.addS (IInt.constS S_E2 1) (IInt.scaleNatS 2 (IInt.sqS S_E2 I))))) :=
    IInt.addS_mem
      (IInt.divS_mem S_E2_pos hop2_lo (IInt.scaleNatS_mem 9 hs2) hop2)
      (IInt.mulS_mem S_E2_pos (IInt.subS_mem (IInt.constS_mem 1) hs2) hop)
  have hg_m := IInt.sqrtS_mem S_E2_pos hg2_lo hg0 hg2 hg2_m
  have hg3_m := IInt.mulS_mem S_E2_pos hg2_m hg_m
  have hkap_m : memS S_E2 (kappa_exact s g) _ := IInt.divS_mem S_E2_pos hg3_lo hkNum hg3_m
  exact ⟨hq.1, hq.2, hnx, hny, hkap_m, hkap_lo⟩

/-- Check Wojtkowski expansion `1 + c2 * (L - d1 - d2) ≥ 25/16` on a pair of precomputed `BoxGeom`s. -/
def checkWojPair (gi g0 : BoxGeom) : Bool :=
  let vx := IInt.subS g0.qx gi.qx
  let vy := IInt.subS g0.qy gi.qy
  let Lsq := IInt.addS (IInt.sqS S_E2 vx) (IInt.sqS S_E2 vy)
  let L := IInt.sqrtS S_E2 Lsq
  let sphi := IInt.divS S_E2 (IInt.addS (IInt.mulS S_E2 vx gi.nx) (IInt.mulS S_E2 vy gi.ny)) L
  let sph0 := IInt.divS S_E2 (IInt.addS (IInt.mulS S_E2 (IInt.negS vx) g0.nx)
    (IInt.mulS S_E2 (IInt.negS vy) g0.ny)) L
  let d1 := IInt.divS S_E2 sphi gi.kap
  let d2 := IInt.divS S_E2 sph0 g0.kap
  let c2 := IInt.divS S_E2 (IInt.constS S_E2 2) d2
  let qRatio := IInt.addS (IInt.constS S_E2 1) (IInt.mulS S_E2 c2 (IInt.subS (IInt.subS L d1) d2))
  gi.ok && g0.ok &&
  decide (0 ≤ Lsq.lo) && decide (0 < L.lo) &&
  decide (0 < sphi.lo) && decide (0 < sph0.lo) &&
  decide (0 < d1.lo) && decide (0 < d2.lo) &&
  decide (25 * (S_E2 : Int) ≤ qRatio.lo * 16)

/-- Soundness of `checkWojPair`. -/
theorem checkWojPair_sound
    {c1 c2 : Fin 4} {I1 I2 : IInt}
    {s1 y1 tN1 g1 s2 y2 tN2 g2 L : Q}
    (hs1 : memS S_E2 s1 I1) (hs2 : memS S_E2 s2 I2)
    (hy10 : 0 ≤ y1) (hy12 : y1 * y1 = (1 - s1 * s1) / (1 + 2 * (s1 * s1)))
    (ht10 : 0 ≤ tN1)
    (ht12 : tN1 * tN1 = (capTan c1 (dy_exact s1 y1)).2 * (capTan c1 (dy_exact s1 y1)).2 +
                        (-(capTan c1 (dy_exact s1 y1)).1) * (-(capTan c1 (dy_exact s1 y1)).1))
    (hg10 : 0 ≤ g1) (hg12 : g1 * g1 = g2_exact s1)
    (hy20 : 0 ≤ y2) (hy22 : y2 * y2 = (1 - s2 * s2) / (1 + 2 * (s2 * s2)))
    (ht20 : 0 ≤ tN2)
    (ht22 : tN2 * tN2 = (capTan c2 (dy_exact s2 y2)).2 * (capTan c2 (dy_exact s2 y2)).2 +
                        (-(capTan c2 (dy_exact s2 y2)).1) * (-(capTan c2 (dy_exact s2 y2)).1))
    (hg20 : 0 ≤ g2) (hg22 : g2 * g2 = g2_exact s2)
    (hL0 : 0 ≤ L)
    (hL2 : L * L = ((capPt c2 s2 y2).1 - (capPt c1 s1 y1).1) * ((capPt c2 s2 y2).1 - (capPt c1 s1 y1).1) +
                   ((capPt c2 s2 y2).2 - (capPt c1 s1 y1).2) * ((capPt c2 s2 y2).2 - (capPt c1 s1 y1).2))
    (hchk : checkWojPair (boxGeom_s c1 I1) (boxGeom_s c2 I2) = true) :
    let vx := (capPt c2 s2 y2).1 - (capPt c1 s1 y1).1
    let vy := (capPt c2 s2 y2).2 - (capPt c1 s1 y1).2
    let n1 := nIn_exact c1 (dy_exact s1 y1) tN1
    let n2 := nIn_exact c2 (dy_exact s2 y2) tN2
    let d1 := ((vx * n1.1 + vy * n1.2) / L) / kappa_exact s1 g1
    let d2 := (((-vx) * n2.1 + (-vy) * n2.2) / L) / kappa_exact s2 g2
    0 < d1 ∧ 0 < d2 ∧ (25 / 16 : Q) ≤ 1 + (2 / d2) * (L - d1 - d2) := by
  unfold checkWojPair at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hok1, hok2⟩, hLsq_lo⟩, hL_lo⟩, _hsphi_lo⟩, _hsph0_lo⟩, hd1_lo⟩, hd2_lo⟩, hq_ge⟩
  have h1 := boxGeom_s_sound hs1 hy10 hy12 ht10 ht12 hg10 hg12 hok1
  have h2 := boxGeom_s_sound hs2 hy20 hy22 ht20 ht22 hg20 hg22 hok2
  have hvx := IInt.subS_mem h2.1 h1.1
  have hvy := IInt.subS_mem h2.2.1 h1.2.1
  have hLsq := IInt.addS_mem (IInt.sqS_mem S_E2_pos hvx) (IInt.sqS_mem S_E2_pos hvy)
  have hL := IInt.sqrtS_mem S_E2_pos hLsq_lo hL0 hL2 hLsq
  have hsphi := IInt.divS_mem S_E2_pos hL_lo
    (IInt.addS_mem (IInt.mulS_mem S_E2_pos hvx h1.2.2.1) (IInt.mulS_mem S_E2_pos hvy h1.2.2.2.1)) hL
  have hsph0 := IInt.divS_mem S_E2_pos hL_lo
    (IInt.addS_mem (IInt.mulS_mem S_E2_pos (IInt.negS_mem hvx) h2.2.2.1)
      (IInt.mulS_mem S_E2_pos (IInt.negS_mem hvy) h2.2.2.2.1)) hL
  have hd1 := IInt.divS_mem S_E2_pos h1.2.2.2.2.2 hsphi h1.2.2.2.2.1
  have hd2 := IInt.divS_mem S_E2_pos h2.2.2.2.2.2 hsph0 h2.2.2.2.2.1
  have hc2 := IInt.divS_mem S_E2_pos hd2_lo (IInt.constS_mem 2) hd2
  have hq := IInt.addS_mem (IInt.constS_mem 1)
    (IInt.mulS_mem S_E2_pos hc2 (IInt.subS_mem (IInt.subS_mem hL hd1) hd2))
  refine ⟨IInt.memS_pos S_E2_pos hd1_lo hd1, IInt.memS_pos S_E2_pos hd2_lo hd2, ?_⟩
  exact IInt.memS_ge_rat S_E2_pos (by decide : (0 : Int) < 16) hq_ge hq

/-- Check one canonical edge type `e : Fin 13` across all `8 × 8 = 64` sub-boxes (precomputing
the 8 geometries on each endpoint arc!). -/
def checkEdgeWoj8 (e : Fin 13) : Bool :=
  let rel : Fin 4 := ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩
  let (si, sj) := edgeArcs e
  let gsI := (IInt.subdivideS (arcIInt si) 8).map (boxGeom_s rel)
  let gs0 := (IInt.subdivideS (arcIInt sj) 8).map (boxGeom_s ⟨0, by decide⟩)
  gsI.all fun gi => gs0.all fun g0 => checkWojPair gi g0

/-- Kernel-verified per-edge certificates for all 13 canonical Wojtkowski edge types at `m = 8`
(64 boxes/edge = 832 boxes total, `Q_{n+1}/Q_n ≥ 25/16 = (5/4)^2`, zero `native_decide`!). -/
private theorem edge0_woj8_check  : checkEdgeWoj8 ⟨0,  by decide⟩ = true := by decide
private theorem edge1_woj8_check  : checkEdgeWoj8 ⟨1,  by decide⟩ = true := by decide
private theorem edge2_woj8_check  : checkEdgeWoj8 ⟨2,  by decide⟩ = true := by decide
private theorem edge3_woj8_check  : checkEdgeWoj8 ⟨3,  by decide⟩ = true := by decide
private theorem edge4_woj8_check  : checkEdgeWoj8 ⟨4,  by decide⟩ = true := by decide
private theorem edge5_woj8_check  : checkEdgeWoj8 ⟨5,  by decide⟩ = true := by decide
private theorem edge6_woj8_check  : checkEdgeWoj8 ⟨6,  by decide⟩ = true := by decide
private theorem edge7_woj8_check  : checkEdgeWoj8 ⟨7,  by decide⟩ = true := by decide
private theorem edge8_woj8_check  : checkEdgeWoj8 ⟨8,  by decide⟩ = true := by decide
private theorem edge9_woj8_check  : checkEdgeWoj8 ⟨9,  by decide⟩ = true := by decide
private theorem edge10_woj8_check : checkEdgeWoj8 ⟨10, by decide⟩ = true := by decide
private theorem edge11_woj8_check : checkEdgeWoj8 ⟨11, by decide⟩ = true := by decide
private theorem edge12_woj8_check : checkEdgeWoj8 ⟨12, by decide⟩ = true := by decide

private theorem all_13_edges_woj8_check (e : Fin 13) : checkEdgeWoj8 e = true := by
  rcases e with ⟨v, hv⟩
  match v, hv with
  | 0,  _ => exact edge0_woj8_check
  | 1,  _ => exact edge1_woj8_check
  | 2,  _ => exact edge2_woj8_check
  | 3,  _ => exact edge3_woj8_check
  | 4,  _ => exact edge4_woj8_check
  | 5,  _ => exact edge5_woj8_check
  | 6,  _ => exact edge6_woj8_check
  | 7,  _ => exact edge7_woj8_check
  | 8,  _ => exact edge8_woj8_check
  | 9,  _ => exact edge9_woj8_check
  | 10, _ => exact edge10_woj8_check
  | 11, _ => exact edge11_woj8_check
  | 12, _ => exact edge12_woj8_check

private theorem arcIInt_div8 (a : SubArc) :
    (((arcIInt a).hi - (arcIInt a).lo) / (8 : Int)) * (8 : Int) = (arcIInt a).hi - (arcIInt a).lo := by
  cases a <;> decide

/-- **Theorem 4(b) (Exact Zero-Sqrt Wojtkowski Certification of ALL 13 Edge Types on $E_2(1)$):**
For every canonical edge type `e : Fin 13` (`(rel_in : si -> 0 : sj)`) and every pair of points
`s_i ∈ arc si`, `s_0 ∈ arc sj` on $E_2(1)$, the optical powers `c1 = 2/d1 > 0`, `c2 = 2/d2 > 0`
satisfy `25 / 16 ≤ 1 + c2 * (L - 2/c1 - 2/c2)` (hence uniform Lyapunov exponent
`λ(x) ≥ ln(5/4) > 0.22314` via `wojtkowski_quad_expansion_lemma`)! -/
theorem E2_13_edges_wojtkowski_certified (e : Fin 13)
    {s1 y1 tN1 g1 s2 y2 tN2 g2 L : Q}
    (hs1 : inSubArc (edgeArcs e).1 s1) (hs2 : inSubArc (edgeArcs e).2 s2)
    (hy10 : 0 ≤ y1) (hy12 : y1 * y1 = (1 - s1 * s1) / (1 + 2 * (s1 * s1)))
    (ht10 : 0 ≤ tN1)
    (ht12 : tN1 * tN1 =
      (capTan ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1)).2 *
      (capTan ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1)).2 +
      (-(capTan ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1)).1) *
      (-(capTan ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1)).1))
    (hg10 : 0 ≤ g1) (hg12 : g1 * g1 = g2_exact s1)
    (hy20 : 0 ≤ y2) (hy22 : y2 * y2 = (1 - s2 * s2) / (1 + 2 * (s2 * s2)))
    (ht20 : 0 ≤ tN2)
    (ht22 : tN2 * tN2 =
      (capTan ⟨0, by decide⟩ (dy_exact s2 y2)).2 * (capTan ⟨0, by decide⟩ (dy_exact s2 y2)).2 +
      (-(capTan ⟨0, by decide⟩ (dy_exact s2 y2)).1) * (-(capTan ⟨0, by decide⟩ (dy_exact s2 y2)).1))
    (hg20 : 0 ≤ g2) (hg22 : g2 * g2 = g2_exact s2)
    (hL0 : 0 ≤ L)
    (hL2 : L * L =
      ((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) *
      ((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) +
      ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2) *
      ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) :
    let c1Cap : Fin 4 := ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩
    let c2Cap : Fin 4 := ⟨0, by decide⟩
    let vx := (capPt c2Cap s2 y2).1 - (capPt c1Cap s1 y1).1
    let vy := (capPt c2Cap s2 y2).2 - (capPt c1Cap s1 y1).2
    let n1 := nIn_exact c1Cap (dy_exact s1 y1) tN1
    let n2 := nIn_exact c2Cap (dy_exact s2 y2) tN2
    let d1 := ((vx * n1.1 + vy * n1.2) / L) / kappa_exact s1 g1
    let d2 := (((-vx) * n2.1 + (-vy) * n2.2) / L) / kappa_exact s2 g2
    let c1 := 2 / d1
    let c2 := 2 / d2
    0 < c1 ∧ 0 < c2 ∧ 2 / c1 + 2 / c2 < L ∧
    (25 / 16 : Q) ≤ 1 + c2 * (L - 2 / c1 - 2 / c2) := by
  have hchk : checkEdgeWoj8 e = true := all_13_edges_woj8_check e
  rcases IInt.subdivideS_mem (by decide) (arcIInt_div8 (edgeArcs e).1) (inSubArc_to_memS hs1) with
    ⟨bI, hbI, hs1_b⟩
  rcases IInt.subdivideS_mem (by decide) (arcIInt_div8 (edgeArcs e).2) (inSubArc_to_memS hs2) with
    ⟨b0, hb0, hs2_b⟩
  unfold checkEdgeWoj8 at hchk
  have hgi_mem : boxGeom_s ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ bI ∈
      (IInt.subdivideS (arcIInt (edgeArcs e).1) 8).map (boxGeom_s ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩) :=
    List.mem_map.mpr ⟨bI, hbI, rfl⟩
  have hg0_mem : boxGeom_s ⟨0, by decide⟩ b0 ∈
      (IInt.subdivideS (arcIInt (edgeArcs e).2) 8).map (boxGeom_s ⟨0, by decide⟩) :=
    List.mem_map.mpr ⟨b0, hb0, rfl⟩
  have hpair : checkWojPair (boxGeom_s ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ bI)
      (boxGeom_s ⟨0, by decide⟩ b0) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hchk _ hgi_mem) _ hg0_mem
  have hres := checkWojPair_sound hs1_b hs2_b hy10 hy12 ht10 ht12 hg10 hg12
    hy20 hy22 ht20 ht22 hg20 hg22 hL0 hL2 hpair
  dsimp only at hres ⊢
  rcases hres with ⟨hd1, hd2, hq⟩
  have hc1_pos : 0 < 2 / (((((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) *
      (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).1 +
      ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2) *
      (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).2) / L) / kappa_exact s1 g1) :=
    Q.div_pos_of_pos (by decide) hd1
  have hc2_pos : 0 < 2 / ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
      (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
      (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
      (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2) :=
    Q.div_pos_of_pos (by decide) hd2
  have h2div : ∀ d : Q, 0 < d → 2 / (2 / d) = d := fun d hd => by
    have hd_ne := Q.ne_of_gt hd; grind
  have h2d1 := h2div _ hd1
  have h2d2 := h2div _ hd2
  rw [h2d1, h2d2]
  have hdef : 0 < L - (((((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) *
      (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).1 +
      ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2) *
      (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).2) / L) / kappa_exact s1 g1) -
      ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
      (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
      (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
      (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2) := by
    have hgt : (0 : Q) < (2 / ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
        (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
        (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
        (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2)) *
        (L - (((((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) *
        (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).1 +
        ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2) *
        (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).2) / L) / kappa_exact s1 g1) -
        ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
        (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
        (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
        (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2)) := by
      have h1 := Q.lt_of_lt_of_le (by decide : (1 : Q) < 25 / 16) hq
      have h2 := Q.sub_pos.mpr h1
      have heq : 1 + (2 / ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
          (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2)) *
          (L - (((((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) *
          (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).1 +
          ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2) *
          (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).2) / L) / kappa_exact s1 g1) -
          ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
          (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2)) - 1 =
        (2 / ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
          (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2)) *
          (L - (((((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) *
          (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).1 +
          ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2) *
          (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).2) / L) / kappa_exact s1 g1) -
          ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
          (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
          (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2)) := by grind
      rw [heq] at h2; exact h2
    have hdiv := Q.div_pos_of_pos hgt hc2_pos
    rw [Q.mul_comm, Q.mul_div_cancel (Q.ne_of_gt hc2_pos)] at hdiv
    exact hdiv
  have hL_gt :
      (((((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1) *
        (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).1 +
        ((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2) *
        (nIn_exact ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ (dy_exact s1 y1) tN1).2) / L) / kappa_exact s1 g1) +
      ((((-((capPt ⟨0, by decide⟩ s2 y2).1 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).1)) *
        (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).1 +
        (-((capPt ⟨0, by decide⟩ s2 y2).2 - (capPt ⟨edgeRel e % 4, Nat.mod_lt _ (by decide)⟩ s1 y1).2)) *
        (nIn_exact ⟨0, by decide⟩ (dy_exact s2 y2) tN2).2) / L) / kappa_exact s2 g2) < L := by
    apply Q.sub_pos.mp
    have heq : ∀ a b : Q, L - (a + b) = L - a - b := fun a b => by grind
    rw [heq]; exact hdef
  exact ⟨hc1_pos, hc2_pos, hL_gt, hq⟩

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `arcs_pairwise_disjoint`: north pole `(0, 1) ∈ 0:C` vs south pole
`(0, -1) ∈ 2:C` have squared Euclidean distance `4 ≥ (1/16)²`. -/
example :
    (1 / 16 : Q) * (1 / 16) ≤
      ((capPt ⟨0, by decide⟩ 0 1).1 - (capPt ⟨2, by decide⟩ 0 1).1) *
      ((capPt ⟨0, by decide⟩ 0 1).1 - (capPt ⟨2, by decide⟩ 0 1).1) +
      ((capPt ⟨0, by decide⟩ 0 1).2 - (capPt ⟨2, by decide⟩ 0 1).2) *
      ((capPt ⟨0, by decide⟩ 0 1).2 - (capPt ⟨2, by decide⟩ 0 1).2) :=
  arcs_pairwise_disjoint (σ₁ := (⟨0, by decide⟩, .C)) (σ₂ := (⟨2, by decide⟩, .C))
    (by decide)
    ⟨by decide, by decide⟩ ⟨by decide, by decide, rfl⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide, rfl⟩

/-- Non-vacuity witness for `wojtkowski_quad_expansion_lemma`: on the vertical period-2 orbit
`0:C -> 2:C` of $E_2(1)$ (`c1 = c2 = 6`, `L = 2`), starting at `(w, u) = (1, 2) ∈ C_6`,
the quadratic form expands by at least `1 + 6 * (2 - 2/6 - 2/6) = 9 ≥ 25/16`. -/
example :
    let v' := applyM2 (wojtStep 6 2) (1, 2)
    inStrictWojtCone 6 v'.1 v'.2 ∧
    0 < wojtQuad 6 1 2 ∧
    (1 + (6 : Q) * (2 - 2 / 6 - 2 / 6)) * wojtQuad 6 1 2 ≤ wojtQuad 6 v'.1 v'.2 :=
  wojtkowski_quad_expansion_lemma 6 6 2 1 2 (by decide) (by decide) (by decide)
    ⟨by decide, by decide⟩

/-- Non-vacuity witness for `E2_13_edges_wojtkowski_certified`: on edge type 3 (`2:C -> 0:C`)
at the poles `s1 = 0, y1 = 1, s2 = 0, y2 = 1, L = 2`, certifies `25/16 ≤ 1 + c2 * (L - 2/c1 - 2/c2)`
(in fact `1 + c2 * (L - 2/c1 - 2/c2) = 9`). -/
example :
    let c1Cap : Fin 4 := ⟨edgeRel ⟨3, by decide⟩ % 4, Nat.mod_lt _ (by decide)⟩
    let c2Cap : Fin 4 := ⟨0, by decide⟩
    let vx := (capPt c2Cap 0 1).1 - (capPt c1Cap 0 1).1
    let vy := (capPt c2Cap 0 1).2 - (capPt c1Cap 0 1).2
    let n1 := nIn_exact c1Cap (dy_exact 0 1) 1
    let n2 := nIn_exact c2Cap (dy_exact 0 1) 1
    let d1 := ((vx * n1.1 + vy * n1.2) / 2) / kappa_exact 0 1
    let d2 := (((-vx) * n2.1 + (-vy) * n2.2) / 2) / kappa_exact 0 1
    let c1 := 2 / d1
    let c2 := 2 / d2
    0 < c1 ∧ 0 < c2 ∧ 2 / c1 + 2 / c2 < 2 ∧
    (25 / 16 : Q) ≤ 1 + c2 * (2 - 2 / c1 - 2 / c2) :=
  E2_13_edges_wojtkowski_certified ⟨3, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end Billiards.Horseshoe
