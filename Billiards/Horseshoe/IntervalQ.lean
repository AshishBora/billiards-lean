/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Part VI, Module 1: Zero-Sqrt Exact Rational & Scaled-Integer Interval Arithmetic (`Billiards/Horseshoe/IntervalQ.lean`)

Provides two complementary, 100% kernel-sound interval arithmetic layers over `Q` with zero
external dependencies:
1. **Exact Rational Intervals (`IQ`):** Closed intervals `[lo, hi] ⊆ Q` with sound `add`, `sub`,
   `neg`, `mul`, `sq`, `inv`, `div`, `subdivide`, the zero-sqrt square-root bracket lemma
   `sqrt_bracket_sound`, reciprocal square-root bracket `inv_sqrt_bracket_sound`, and the
   variational boundary-sign soundness lemmas `unit_dot_sum_pos_of_brackets` and
   `unit_dot_sum_neg_of_brackets`.
2. **Fixed-Scale Integer Intervals (`IInt`):** Represents `[lo / S, hi / S] ⊆ Q` via
   `memS S x I : Prop := Q.ofInt I.lo ≤ x * Q.ofInt S ∧ x * Q.ofInt S ≤ Q.ofInt I.hi`, avoiding
   `Q` GCD overhead during kernel reduction (`decide`, zero `native_decide`!). Every operation
   (`constS`, `negS`, `addS`, `subS`, `scaleS`, `mulS`, `sqS`, `invS`, `divS`, `sqrtS`,
   `subdivideS`) is proved sound against `Q`.
-/

namespace Billiards.Horseshoe

open Billiards.NoSlip

-- ============================================================================
-- Helper order lemmas for Q
-- ============================================================================

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  rw [Q.le_def, Q.le_def]; omega

theorem Q.lt_or_ge (a b : Q) : a < b ∨ b ≤ a := by
  rw [Q.lt_def, Q.le_def]; omega

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := Q.add_le_add_right h1 c
  have h2' := Q.add_le_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h2'
  exact Q.le_trans h1' h2'

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h1' := Q.add_lt_add_right h1 c
  have h2' := Q.add_lt_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h2'
  exact Q.lt_trans h1' h2'

theorem Q.sub_le_sub {a b c d : Q} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  Q.add_le_add h1 (Q.neg_le_neg h2)

theorem Q.le_of_sq_le_sq {a b : Q} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases Q.lt_or_ge b a with hlt | hle
  · exfalso
    have h1 := Q.mul_le_mul_of_nonneg_left (Q.le_of_lt hlt) hb
    have h2 := Q.mul_lt_mul_of_pos_right hlt (Q.lt_of_le_of_lt hb hlt)
    exact Q.ne_of_lt (Q.lt_of_le_of_lt h (Q.lt_of_le_of_lt h1 h2)) rfl
  · exact hle

theorem Q.inv_le_inv_of_pos {a b : Q} (ha : 0 < a) (hab : a ≤ b) : Q.inv b ≤ Q.inv a := by
  have hb : 0 < b := Q.lt_of_lt_of_le ha hab
  have h1 := Q.mul_le_mul_of_nonneg_left hab (Q.le_of_lt (Q.inv_pos_of_pos ha))
  rw [Q.inv_mul_cancel (Q.ne_of_gt ha)] at h1
  have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt (Q.inv_pos_of_pos hb))
  rw [Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel (Q.ne_of_gt hb), Q.mul_one] at h2
  exact h2

theorem Q.ofInt_le_iff {a b : Int} : Q.ofInt a ≤ Q.ofInt b ↔ a ≤ b := by
  rw [Q.le_def]; simp

theorem Q.ofInt_lt_iff {a b : Int} : Q.ofInt a < Q.ofInt b ↔ a < b := by
  rw [Q.lt_def]; simp

theorem Q.ofInt_nonneg_iff {a : Int} : (0 : Q) ≤ Q.ofInt a ↔ 0 ≤ a := by
  change Q.ofInt 0 ≤ Q.ofInt a ↔ 0 ≤ a
  exact Q.ofInt_le_iff

theorem Q.ofInt_pos_iff {a : Int} : (0 : Q) < Q.ofInt a ↔ 0 < a := by
  change Q.ofInt 0 < Q.ofInt a ↔ 0 < a
  exact Q.ofInt_lt_iff

theorem Q.min_le_left (a b : Q) : (if a ≤ b then a else b) ≤ a := by
  split
  · exact Q.le_refl a
  · rename_i h; rcases Q.le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

theorem Q.min_le_right (a b : Q) : (if a ≤ b then a else b) ≤ b := by
  split
  · assumption
  · exact Q.le_refl b

theorem Q.le_max_left (a b : Q) : a ≤ (if a ≤ b then b else a) := by
  split
  · assumption
  · exact Q.le_refl a

theorem Q.le_max_right (a b : Q) : b ≤ (if a ≤ b then b else a) := by
  split
  · exact Q.le_refl b
  · rename_i h; rcases Q.le_total a b with h1 | h2
    · exact absurd h1 h
    · exact h2

theorem Q.mul_le_of_nonpos_left {a b c : Q} (h : b ≤ c) (ha : a ≤ 0) : a * c ≤ a * b := by
  have hna : 0 ≤ -a := by
    have h1 := Q.neg_le_neg ha; rw [Q.neg_zero] at h1; exact h1
  have h1 := Q.mul_le_mul_of_nonneg_left h hna
  rw [Q.neg_mul, Q.neg_mul] at h1
  have h2 := Q.neg_le_neg h1
  rw [Q.neg_neg, Q.neg_neg] at h2
  exact h2

theorem Q.mul_le_of_nonpos_right {a b c : Q} (h : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  rw [Q.mul_comm b c, Q.mul_comm a c]
  exact Q.mul_le_of_nonpos_left h hc

-- ============================================================================
-- Part 1: Exact Rational Interval Type `IQ`
-- ============================================================================

/-- Exact rational closed interval `[lo, hi]` with `lo ≤ hi`. -/
structure IQ where
  lo : Q
  hi : Q
  valid : lo ≤ hi

namespace IQ

/-- Membership predicate `x ∈ [I.lo, I.hi]`. -/
def mem (x : Q) (I : IQ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Point interval `[a, a]`. -/
def point (a : Q) : IQ := ⟨a, a, Q.le_refl a⟩

theorem mem_point (a : Q) : mem a (point a) := ⟨Q.le_refl a, Q.le_refl a⟩

/-- Negation `-[a, b] = [-b, -a]`. -/
def neg (I : IQ) : IQ := ⟨-I.hi, -I.lo, Q.neg_le_neg I.valid⟩

theorem neg_mem {x : Q} {I : IQ} (hx : mem x I) : mem (-x) (neg I) :=
  ⟨Q.neg_le_neg hx.2, Q.neg_le_neg hx.1⟩

/-- Addition `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : IQ) : IQ := ⟨I.lo + J.lo, I.hi + J.hi, Q.add_le_add I.valid J.valid⟩

theorem add_mem {x y : Q} {I J : IQ} (hx : mem x I) (hy : mem y J) :
    mem (x + y) (add I J) :=
  ⟨Q.add_le_add hx.1 hy.1, Q.add_le_add hx.2 hy.2⟩

/-- Subtraction `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (I J : IQ) : IQ := ⟨I.lo - J.hi, I.hi - J.lo, Q.sub_le_sub I.valid J.valid⟩

theorem sub_mem {x y : Q} {I J : IQ} (hx : mem x I) (hy : mem y J) :
    mem (x - y) (sub I J) :=
  ⟨Q.sub_le_sub hx.1 hy.2, Q.sub_le_sub hx.2 hy.1⟩

/-- Auxiliary min/max on `Q`. -/
def minQ (a b : Q) : Q := if a ≤ b then a else b
def maxQ (a b : Q) : Q := if a ≤ b then b else a

theorem min4_le_max4 (a b c d : Q) :
    minQ (minQ a b) (minQ c d) ≤ maxQ (maxQ a b) (maxQ c d) :=
  Q.le_trans (Q.le_trans (Q.min_le_left _ _) (Q.min_le_left a b))
    (Q.le_trans (Q.le_max_left a b) (Q.le_max_left _ _))

/-- Multiplication of two rational intervals via the 4 corner products. -/
def mul (I J : IQ) : IQ :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨minQ (minQ p1 p2) (minQ p3 p4), maxQ (maxQ p1 p2) (maxQ p3 p4), min4_le_max4 p1 p2 p3 p4⟩

theorem minQ_le_minQ {a b c d : Q} (h1 : a ≤ c) (h2 : b ≤ d) : minQ a b ≤ minQ c d := by
  by_cases h : c ≤ d
  · have hmin : minQ c d = c := if_pos h
    rw [hmin]; exact Q.le_trans (Q.min_le_left a b) h1
  · have hmin : minQ c d = d := if_neg h
    rw [hmin]; exact Q.le_trans (Q.min_le_right a b) h2

theorem maxQ_le_maxQ {a b c d : Q} (h1 : a ≤ c) (h2 : b ≤ d) : maxQ a b ≤ maxQ c d := by
  by_cases h : a ≤ b
  · have hmax : maxQ a b = b := if_pos h
    rw [hmax]; exact Q.le_trans h2 (Q.le_max_right c d)
  · have hmax : maxQ a b = a := if_neg h
    rw [hmax]; exact Q.le_trans h1 (Q.le_max_left c d)

/-- Helper: `x * y` is bounded by the 4 corner products. -/
theorem mul_corner_bounds {x y a b c d : Q}
    (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    minQ (minQ (a * c) (a * d)) (minQ (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ maxQ (maxQ (a * c) (a * d)) (maxQ (b * c) (b * d)) := by
  have hstep1 : minQ (a * y) (b * y) ≤ x * y ∧ x * y ≤ maxQ (a * y) (b * y) := by
    rcases Q.le_total 0 y with hy | hy
    · exact ⟨Q.le_trans (Q.min_le_left _ _) (Q.mul_le_mul_of_nonneg_right hx1 hy),
             Q.le_trans (Q.mul_le_mul_of_nonneg_right hx2 hy) (Q.le_max_right _ _)⟩
    · exact ⟨Q.le_trans (Q.min_le_right _ _) (Q.mul_le_of_nonpos_right hx2 hy),
             Q.le_trans (Q.mul_le_of_nonpos_right hx1 hy) (Q.le_max_left _ _)⟩
  have hstep_a : minQ (a * c) (a * d) ≤ a * y ∧ a * y ≤ maxQ (a * c) (a * d) := by
    rcases Q.le_total 0 a with ha | ha
    · exact ⟨Q.le_trans (Q.min_le_left _ _) (Q.mul_le_mul_of_nonneg_left hy1 ha),
             Q.le_trans (Q.mul_le_mul_of_nonneg_left hy2 ha) (Q.le_max_right _ _)⟩
    · exact ⟨Q.le_trans (Q.min_le_right _ _) (Q.mul_le_of_nonpos_left hy2 ha),
             Q.le_trans (Q.mul_le_of_nonpos_left hy1 ha) (Q.le_max_left _ _)⟩
  have hstep_b : minQ (b * c) (b * d) ≤ b * y ∧ b * y ≤ maxQ (b * c) (b * d) := by
    rcases Q.le_total 0 b with hb | hb
    · exact ⟨Q.le_trans (Q.min_le_left _ _) (Q.mul_le_mul_of_nonneg_left hy1 hb),
             Q.le_trans (Q.mul_le_mul_of_nonneg_left hy2 hb) (Q.le_max_right _ _)⟩
    · exact ⟨Q.le_trans (Q.min_le_right _ _) (Q.mul_le_of_nonpos_left hy2 hb),
             Q.le_trans (Q.mul_le_of_nonpos_left hy1 hb) (Q.le_max_left _ _)⟩
  exact ⟨Q.le_trans (minQ_le_minQ hstep_a.1 hstep_b.1) hstep1.1,
         Q.le_trans hstep1.2 (maxQ_le_maxQ hstep_a.2 hstep_b.2)⟩

theorem mul_mem {x y : Q} {I J : IQ} (hx : mem x I) (hy : mem y J) :
    mem (x * y) (mul I J) :=
  mul_corner_bounds hx.1 hx.2 hy.1 hy.2

/-- Squaring a rational interval `[a, b]` tightly. -/
def sq (I : IQ) : IQ :=
  if h1 : 0 ≤ I.lo then
    ⟨I.lo * I.lo, I.hi * I.hi,
      Q.le_trans (Q.mul_le_mul_of_nonneg_left I.valid h1)
        (Q.mul_le_mul_of_nonneg_right I.valid (Q.le_trans h1 I.valid))⟩
  else if h2 : I.hi ≤ 0 then
    ⟨I.hi * I.hi, I.lo * I.lo,
      Q.le_trans (Q.mul_le_of_nonpos_left I.valid h2)
        (Q.mul_le_of_nonpos_right I.valid (Q.le_trans I.valid h2))⟩
  else
    ⟨0, maxQ (I.lo * I.lo) (I.hi * I.hi),
      Q.le_trans (Q.sq_nonneg I.lo) (Q.le_max_left _ _)⟩

theorem sq_mem {x : Q} {I : IQ} (hx : mem x I) : mem (x * x) (sq I) := by
  unfold sq
  split
  · rename_i h1
    have hx0 : 0 ≤ x := Q.le_trans h1 hx.1
    exact ⟨Q.le_trans (Q.mul_le_mul_of_nonneg_left hx.1 h1) (Q.mul_le_mul_of_nonneg_right hx.1 hx0),
           Q.le_trans (Q.mul_le_mul_of_nonneg_left hx.2 hx0)
             (Q.mul_le_mul_of_nonneg_right hx.2 (Q.le_trans hx0 hx.2))⟩
  · split
    · rename_i h2
      have hx0 : x ≤ 0 := Q.le_trans hx.2 h2
      exact ⟨Q.le_trans (Q.mul_le_of_nonpos_left hx.2 h2) (Q.mul_le_of_nonpos_right hx.2 hx0),
             Q.le_trans (Q.mul_le_of_nonpos_left hx.1 hx0)
               (Q.mul_le_of_nonpos_right hx.1 (Q.le_trans hx.1 hx0))⟩
    · refine ⟨Q.sq_nonneg x, ?_⟩
      rcases Q.le_total 0 x with hx0 | hx0
      · exact Q.le_trans (Q.le_trans (Q.mul_le_mul_of_nonneg_left hx.2 hx0)
          (Q.mul_le_mul_of_nonneg_right hx.2 (Q.le_trans hx0 hx.2))) (Q.le_max_right _ _)
      · exact Q.le_trans (Q.le_trans (Q.mul_le_of_nonpos_left hx.1 hx0)
          (Q.mul_le_of_nonpos_right hx.1 (Q.le_trans hx.1 hx0))) (Q.le_max_left _ _)

/-- Reciprocal of a strictly positive interval `0 < I.lo`. -/
def invPos (I : IQ) (hpos : 0 < I.lo) : IQ :=
  ⟨Q.inv I.hi, Q.inv I.lo, Q.inv_le_inv_of_pos hpos I.valid⟩

theorem invPos_mem {x : Q} {I : IQ} (hpos : 0 < I.lo) (hx : mem x I) :
    mem (Q.inv x) (invPos I hpos) :=
  ⟨Q.inv_le_inv_of_pos (Q.lt_of_lt_of_le hpos hx.1) hx.2,
   Q.inv_le_inv_of_pos hpos hx.1⟩

/-- Division by a strictly positive interval `0 < J.lo`. -/
def divPos (I J : IQ) (hpos : 0 < J.lo) : IQ :=
  mul I (invPos J hpos)

theorem divPos_mem {x y : Q} {I J : IQ} (hpos : 0 < J.lo) (hx : mem x I) (hy : mem y J) :
    mem (x / y) (divPos I J hpos) :=
  mul_mem hx (invPos_mem hpos hy)

end IQ

-- ============================================================================
-- Part 2: Zero-Sqrt Square-Root Bracket & Variational Sign Soundness Lemmas
-- ============================================================================

/-- **Zero-Sqrt Rational Square-Root Bracket Lemma (`sqrt_bracket_sound`):**
If `0 ≤ r`, `r² ≤ A ≤ R²`, `0 ≤ R`, and `s ≥ 0` satisfies `s² = A`, then `r ≤ s ∧ s ≤ R`. -/
theorem sqrt_bracket_sound {r R A s : Q}
    (_hr : 0 ≤ r) (hR : 0 ≤ R) (hs : 0 ≤ s)
    (hlo : r * r ≤ A) (hhi : A ≤ R * R) (heq : s * s = A) :
    r ≤ s ∧ s ≤ R := by
  have h1 : r * r ≤ s * s := heq.symm ▸ hlo
  have h2 : s * s ≤ R * R := heq.symm ▸ hhi
  exact ⟨Q.le_of_sq_le_sq hs h1, Q.le_of_sq_le_sq hR h2⟩

/-- **Zero-Sqrt Reciprocal Square-Root Bracket (`inv_sqrt_bracket_sound`):**
For positive brackets `0 < r`, `0 < R` enclosing `s = √A`, `0 < s` and `1/R ≤ 1/s ≤ 1/r`. -/
theorem inv_sqrt_bracket_sound {r R A s : Q}
    (hr : 0 < r) (hR : 0 < R) (hs : 0 ≤ s)
    (hlo : r * r ≤ A) (hhi : A ≤ R * R) (heq : s * s = A) :
    0 < s ∧ Q.inv R ≤ Q.inv s ∧ Q.inv s ≤ Q.inv r := by
  have ⟨hs1, hs2⟩ := sqrt_bracket_sound (Q.le_of_lt hr) (Q.le_of_lt hR) hs hlo hhi heq
  have hs_pos : 0 < s := Q.lt_of_lt_of_le hr hs1
  exact ⟨hs_pos, Q.inv_le_inv_of_pos hs_pos hs2, Q.inv_le_inv_of_pos hr hs1⟩

/-- Helper: lower bound on `N / s` from `l ≤ N` and `0 < r ≤ s ≤ R`. -/
theorem div_lb_of_bracket {N l r R s : Q}
    (hr : 0 < r) (hs1 : r ≤ s) (hs2 : s ≤ R) (hN : l ≤ N) :
    (if 0 ≤ l then l / R else l / r) ≤ N / s := by
  have hs_pos : 0 < s := Q.lt_of_lt_of_le hr hs1
  have hR_pos : 0 < R := Q.lt_of_lt_of_le hs_pos hs2
  have h1 : l / s ≤ N / s := Q.div_le_div_of_pos_right hN hs_pos
  refine Q.le_trans ?_ h1
  split
  · rename_i hl
    exact Q.mul_le_mul_of_nonneg_left (Q.inv_le_inv_of_pos hs_pos hs2) hl
  · rename_i hnl
    have hl : l ≤ 0 := by
      rcases Q.le_total 0 l with h | h
      · exact absurd h hnl
      · exact h
    exact Q.mul_le_of_nonpos_left (Q.inv_le_inv_of_pos hr hs1) hl

/-- Helper: upper bound on `N / s` from `N ≤ u` and `0 < r ≤ s ≤ R`. -/
theorem div_ub_of_bracket {N u r R s : Q}
    (hr : 0 < r) (hs1 : r ≤ s) (hs2 : s ≤ R) (hN : N ≤ u) :
    N / s ≤ (if 0 ≤ u then u / r else u / R) := by
  have hs_pos : 0 < s := Q.lt_of_lt_of_le hr hs1
  have h1 : N / s ≤ u / s := Q.div_le_div_of_pos_right hN hs_pos
  refine Q.le_trans h1 ?_
  split
  · rename_i hu
    exact Q.mul_le_mul_of_nonneg_left (Q.inv_le_inv_of_pos hr hs1) hu
  · rename_i hnu
    have hu : u ≤ 0 := by
      rcases Q.le_total 0 u with h | h
      · exact absurd h hnu
      · exact h
    exact Q.mul_le_of_nonpos_left (Q.inv_le_inv_of_pos hs_pos hs2) hu

/-- **Zero-Sqrt Variational Boundary-Sign Soundness Lemma (`unit_dot_sum_pos_of_brackets`):**
Proves purely over `Q` that if two squared lengths `A, B` have positive sqrt brackets `[rA, RA]`
and `[rB, RB]` and dot-product numerators satisfy `l1 ≤ N1` and `l2 ≤ N2`, then positivity of the
explicit rational lower bound implies `0 < N1 / sA + N2 / sB`. -/
theorem unit_dot_sum_pos_of_brackets
    {A B sA sB rA RA rB RB N1 N2 l1 l2 : Q}
    (hrA : 0 < rA) (hRA : 0 < RA) (hsA : 0 ≤ sA)
    (hAlo : rA * rA ≤ A) (hAhi : A ≤ RA * RA) (hAeq : sA * sA = A)
    (hrB : 0 < rB) (hRB : 0 < RB) (hsB : 0 ≤ sB)
    (hBlo : rB * rB ≤ B) (hBhi : B ≤ RB * RB) (hBeq : sB * sB = B)
    (hN1 : l1 ≤ N1) (hN2 : l2 ≤ N2)
    (hpos : 0 < (if 0 ≤ l1 then l1 / RA else l1 / rA) + (if 0 ≤ l2 then l2 / RB else l2 / rB)) :
    0 < N1 / sA + N2 / sB := by
  have ⟨hsA1, hsA2⟩ := sqrt_bracket_sound (Q.le_of_lt hrA) (Q.le_of_lt hRA) hsA hAlo hAhi hAeq
  have ⟨hsB1, hsB2⟩ := sqrt_bracket_sound (Q.le_of_lt hrB) (Q.le_of_lt hRB) hsB hBlo hBhi hBeq
  have hb1 := div_lb_of_bracket hrA hsA1 hsA2 hN1
  have hb2 := div_lb_of_bracket hrB hsB1 hsB2 hN2
  exact Q.lt_of_lt_of_le hpos (Q.add_le_add hb1 hb2)

/-- Symmetric negative-sign version for the right endpoint of each arc. -/
theorem unit_dot_sum_neg_of_brackets
    {A B sA sB rA RA rB RB N1 N2 u1 u2 : Q}
    (hrA : 0 < rA) (hRA : 0 < RA) (hsA : 0 ≤ sA)
    (hAlo : rA * rA ≤ A) (hAhi : A ≤ RA * RA) (hAeq : sA * sA = A)
    (hrB : 0 < rB) (hRB : 0 < RB) (hsB : 0 ≤ sB)
    (hBlo : rB * rB ≤ B) (hBhi : B ≤ RB * RB) (hBeq : sB * sB = B)
    (hN1 : N1 ≤ u1) (hN2 : N2 ≤ u2)
    (hneg : (if 0 ≤ u1 then u1 / rA else u1 / RA) + (if 0 ≤ u2 then u2 / rB else u2 / RB) < 0) :
    N1 / sA + N2 / sB < 0 := by
  have ⟨hsA1, hsA2⟩ := sqrt_bracket_sound (Q.le_of_lt hrA) (Q.le_of_lt hRA) hsA hAlo hAhi hAeq
  have ⟨hsB1, hsB2⟩ := sqrt_bracket_sound (Q.le_of_lt hrB) (Q.le_of_lt hRB) hsB hBlo hBhi hBeq
  have hb1 := div_ub_of_bracket hrA hsA1 hsA2 hN1
  have hb2 := div_ub_of_bracket hrB hsB1 hsB2 hN2
  exact Q.lt_of_le_of_lt (Q.add_le_add hb1 hb2) hneg

-- ============================================================================
-- Part 3: Fixed-Scale Integer Intervals (`IInt`) for Fast Kernel Reduction
-- ============================================================================

/-- Fixed-scale integer interval representing `[lo / S, hi / S] ⊆ Q`. -/
structure IInt where
  lo : Int
  hi : Int
  deriving DecidableEq

/-- Exact floor division by positive `d : Nat`: `fdiv a d * d ≤ a`.
Note that for `d > 0`, Euclidean division `Int.ediv` equals floor division. -/
def fdiv (a : Int) (d : Nat) : Int := Int.ediv a (d : Int)

/-- Exact ceiling division by positive `d : Nat`: `a ≤ cdiv a d * d`. -/
def cdiv (a : Int) (d : Nat) : Int := -Int.ediv (-a) (d : Int)

theorem fdiv_mul_le (a : Int) {d : Nat} (hd : 0 < d) : fdiv a d * (d : Int) ≤ a := by
  unfold fdiv
  have hd_ne : (d : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hmod : 0 ≤ Int.emod a (d : Int) := Int.emod_nonneg a hd_ne
  have hdiv : (d : Int) * Int.ediv a (d : Int) + Int.emod a (d : Int) = a := Int.ediv_add_emod a d
  grind

theorem le_cdiv_mul (a : Int) {d : Nat} (hd : 0 < d) : a ≤ cdiv a d * (d : Int) := by
  unfold cdiv
  have h := fdiv_mul_le (-a) hd
  unfold fdiv at h
  grind

/-- Binary-search integer square-root bracket `(lo, hi)` satisfying `lo² ≤ n < hi²`.
Zero external dependencies; 40 iterations suffices for all `n < 2^40`. -/
def isqrtLoop (n lo hi : Nat) : Nat → Nat × Nat
  | 0 => (lo, hi)
  | fuel + 1 =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtLoop n mid hi fuel
      else isqrtLoop n lo mid fuel
    else (lo, hi)

theorem isqrtLoop_spec (n lo hi fuel : Nat) (hlo : lo * lo ≤ n) (hhi : n < hi * hi) :
    (isqrtLoop n lo hi fuel).1 * (isqrtLoop n lo hi fuel).1 ≤ n ∧
    n < (isqrtLoop n lo hi fuel).2 * (isqrtLoop n lo hi fuel).2 := by
  induction fuel generalizing lo hi with
  | zero => exact ⟨hlo, hhi⟩
  | succ fuel ih =>
    unfold isqrtLoop
    dsimp only
    split
    · split
      · rename_i hmid
        exact ih ((lo + hi) / 2) hi hmid hhi
      · rename_i hmid
        exact ih lo ((lo + hi) / 2) hlo (by omega)
    · exact ⟨hlo, hhi⟩

def isqrtBracket (n : Nat) : Nat × Nat :=
  if n < 1048576 * 1048576 then isqrtLoop n 0 1048576 20
  else isqrtLoop n 0 (n + 1) 44

theorem isqrtBracket_spec (n : Nat) :
    (isqrtBracket n).1 * (isqrtBracket n).1 ≤ n ∧
    n < (isqrtBracket n).2 * (isqrtBracket n).2 := by
  unfold isqrtBracket
  split
  · rename_i hlt
    exact isqrtLoop_spec n 0 1048576 20 (Nat.zero_le n) hlt
  · exact isqrtLoop_spec n 0 (n + 1) 44 (Nat.zero_le n) (by
      have h : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega)

/-- Semantic membership of `x : Q` in scaled integer interval `I` at scale `S : Nat`:
`I.lo ≤ x * S ≤ I.hi`. -/
def memS (S : Nat) (x : Q) (I : IInt) : Prop :=
  Q.ofInt I.lo ≤ x * Q.ofInt (S : Int) ∧ x * Q.ofInt (S : Int) ≤ Q.ofInt I.hi

namespace IInt

/-- Constant integer `n` at scale `S`. -/
def constS (S : Nat) (n : Int) : IInt := ⟨n * (S : Int), n * (S : Int)⟩

theorem constS_mem {S : Nat} (n : Int) : memS S (Q.ofInt n) (constS S n) := by
  unfold memS constS
  rw [Q.ofInt_mul]
  exact ⟨Q.le_refl _, Q.le_refl _⟩

/-- Negation `-I`. -/
def negS (I : IInt) : IInt := ⟨-I.hi, -I.lo⟩

theorem negS_mem {S : Nat} {x : Q} {I : IInt} (hx : memS S x I) : memS S (-x) (negS I) := by
  unfold memS negS
  rw [Q.neg_mul, Q.ofInt_neg, Q.ofInt_neg]
  exact ⟨Q.neg_le_neg hx.2, Q.neg_le_neg hx.1⟩

/-- Addition `I + J`. -/
def addS (I J : IInt) : IInt := ⟨I.lo + J.lo, I.hi + J.hi⟩

theorem addS_mem {S : Nat} {x y : Q} {I J : IInt} (hx : memS S x I) (hy : memS S y J) :
    memS S (x + y) (addS I J) := by
  unfold memS addS
  rw [Q.right_distrib, Q.ofInt_add, Q.ofInt_add]
  exact ⟨Q.add_le_add hx.1 hy.1, Q.add_le_add hx.2 hy.2⟩

/-- Subtraction `I - J`. -/
def subS (I J : IInt) : IInt := ⟨I.lo - J.hi, I.hi - J.lo⟩

theorem subS_mem {S : Nat} {x y : Q} {I J : IInt} (hx : memS S x I) (hy : memS S y J) :
    memS S (x - y) (subS I J) := by
  unfold memS subS
  rw [Q.sub_mul, Q.ofInt_sub, Q.ofInt_sub]
  exact ⟨Q.sub_le_sub hx.1 hy.2, Q.sub_le_sub hx.2 hy.1⟩

/-- Exact multiplication by a nonnegative integer constant `k ≥ 0`. -/
def scaleNatS (k : Nat) (I : IInt) : IInt := ⟨(k : Int) * I.lo, (k : Int) * I.hi⟩

theorem scaleNatS_mem {S : Nat} (k : Nat) {x : Q} {I : IInt} (hx : memS S x I) :
    memS S (Q.ofInt (k : Int) * x) (scaleNatS k I) := by
  unfold memS scaleNatS
  rw [Q.mul_assoc, Q.ofInt_mul, Q.ofInt_mul]
  have hk : (0 : Q) ≤ Q.ofInt (k : Int) := Q.ofInt_nonneg_iff.mpr (Int.natCast_nonneg k)
  exact ⟨Q.mul_le_mul_of_nonneg_left hx.1 hk, Q.mul_le_mul_of_nonneg_left hx.2 hk⟩

/-- Integer min/max helpers. -/
def minI (a b : Int) : Int := if a ≤ b then a else b
def maxI (a b : Int) : Int := if a ≤ b then b else a

theorem ofInt_minI (a b : Int) : Q.ofInt (minI a b) = IQ.minQ (Q.ofInt a) (Q.ofInt b) := by
  unfold minI IQ.minQ
  by_cases h : a ≤ b
  · have hq : Q.ofInt a ≤ Q.ofInt b := Q.ofInt_le_iff.mpr h
    simp [h, hq]
  · have hq : ¬(Q.ofInt a ≤ Q.ofInt b) := fun h' => h (Q.ofInt_le_iff.mp h')
    simp [h, hq]

theorem ofInt_maxI (a b : Int) : Q.ofInt (maxI a b) = IQ.maxQ (Q.ofInt a) (Q.ofInt b) := by
  unfold maxI IQ.maxQ
  by_cases h : a ≤ b
  · have hq : Q.ofInt a ≤ Q.ofInt b := Q.ofInt_le_iff.mpr h
    simp [h, hq]
  · have hq : ¬(Q.ofInt a ≤ Q.ofInt b) := fun h' => h (Q.ofInt_le_iff.mp h')
    simp [h, hq]

/-- Outward-rounded multiplication at scale `S`. -/
def mulS (S : Nat) (I J : IInt) : IInt :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := minI (minI p1 p2) (minI p3 p4)
  let mx := maxI (maxI p1 p2) (maxI p3 p4)
  ⟨fdiv mn S, cdiv mx S⟩

theorem mulS_mem {S : Nat} (hS : 0 < S) {x y : Q} {I J : IInt}
    (hx : memS S x I) (hy : memS S y J) : memS S (x * y) (mulS S I J) := by
  unfold memS mulS
  have hS_pos : (0 : Q) < Q.ofInt (S : Int) := Q.ofInt_pos_iff.mpr (Int.natCast_pos.mpr hS)
  have hcorners := IQ.mul_corner_bounds hx.1 hx.2 hy.1 hy.2
  have hprod : (x * Q.ofInt (S : Int)) * (y * Q.ofInt (S : Int)) =
      (x * y * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by grind
  rw [hprod] at hcorners
  have hmn : Q.ofInt (fdiv (minI (minI (I.lo * J.lo) (I.lo * J.hi))
      (minI (I.hi * J.lo) (I.hi * J.hi))) S) * Q.ofInt (S : Int) ≤
      (x * y * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by
    rw [← Q.ofInt_mul]
    have hf := Q.ofInt_le_iff.mpr (fdiv_mul_le (minI (minI (I.lo * J.lo) (I.lo * J.hi))
      (minI (I.hi * J.lo) (I.hi * J.hi))) hS)
    have heq : Q.ofInt (minI (minI (I.lo * J.lo) (I.lo * J.hi)) (minI (I.hi * J.lo) (I.hi * J.hi))) =
        IQ.minQ (IQ.minQ (Q.ofInt I.lo * Q.ofInt J.lo) (Q.ofInt I.lo * Q.ofInt J.hi))
          (IQ.minQ (Q.ofInt I.hi * Q.ofInt J.lo) (Q.ofInt I.hi * Q.ofInt J.hi)) := by
      simp only [ofInt_minI, Q.ofInt_mul]
    rw [heq] at hf
    exact Q.le_trans hf hcorners.1
  have hmx : (x * y * Q.ofInt (S : Int)) * Q.ofInt (S : Int) ≤
      Q.ofInt (cdiv (maxI (maxI (I.lo * J.lo) (I.lo * J.hi))
      (maxI (I.hi * J.lo) (I.hi * J.hi))) S) * Q.ofInt (S : Int) := by
    rw [← Q.ofInt_mul]
    have hc := Q.ofInt_le_iff.mpr (le_cdiv_mul (maxI (maxI (I.lo * J.lo) (I.lo * J.hi))
      (maxI (I.hi * J.lo) (I.hi * J.hi))) hS)
    have heq : Q.ofInt (maxI (maxI (I.lo * J.lo) (I.lo * J.hi)) (maxI (I.hi * J.lo) (I.hi * J.hi))) =
        IQ.maxQ (IQ.maxQ (Q.ofInt I.lo * Q.ofInt J.lo) (Q.ofInt I.lo * Q.ofInt J.hi))
          (IQ.maxQ (Q.ofInt I.hi * Q.ofInt J.lo) (Q.ofInt I.hi * Q.ofInt J.hi)) := by
      simp only [ofInt_maxI, Q.ofInt_mul]
    rw [heq] at hc
    exact Q.le_trans hcorners.2 hc
  have hcancel : ∀ a b : Q, a * Q.ofInt (S : Int) ≤ b * Q.ofInt (S : Int) → a ≤ b := by
    intro a b h
    have h1 := Q.div_le_div_of_pos_right h hS_pos
    rw [Q.mul_div_cancel (Q.ne_of_gt hS_pos), Q.mul_div_cancel (Q.ne_of_gt hS_pos)] at h1
    exact h1
  exact ⟨hcancel _ _ hmn, hcancel _ _ hmx⟩

/-- Tight outward-rounded squaring at scale `S`. -/
def sqS (S : Nat) (I : IInt) : IInt :=
  if 0 ≤ I.lo then
    ⟨fdiv (I.lo * I.lo) S, cdiv (I.hi * I.hi) S⟩
  else if I.hi ≤ 0 then
    ⟨fdiv (I.hi * I.hi) S, cdiv (I.lo * I.lo) S⟩
  else
    ⟨0, cdiv (maxI (I.lo * I.lo) (I.hi * I.hi)) S⟩

theorem sqS_mem {S : Nat} (hS : 0 < S) {x : Q} {I : IInt} (hx : memS S x I) :
    memS S (x * x) (sqS S I) := by
  have hS_pos : (0 : Q) < Q.ofInt (S : Int) := Q.ofInt_pos_iff.mpr (Int.natCast_pos.mpr hS)
  have hS_ne : Q.ofInt (S : Int) ≠ 0 := Q.ne_of_gt hS_pos
  have hprod : (x * Q.ofInt (S : Int)) * (x * Q.ofInt (S : Int)) =
      (x * x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by grind
  have hcancel : ∀ a b : Q, a * Q.ofInt (S : Int) ≤ b * Q.ofInt (S : Int) → a ≤ b := by
    intro a b h
    have h1 := Q.div_le_div_of_pos_right h hS_pos
    rw [Q.mul_div_cancel hS_ne, Q.mul_div_cancel hS_ne] at h1
    exact h1
  unfold memS sqS
  split
  · rename_i h1
    have h1q : (0 : Q) ≤ Q.ofInt I.lo := Q.ofInt_nonneg_iff.mpr h1
    have hx0 : (0 : Q) ≤ x * Q.ofInt (S : Int) := Q.le_trans h1q hx.1
    have hlo : Q.ofInt (I.lo * I.lo) ≤ (x * x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by
      rw [← hprod, Q.ofInt_mul]
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hx.1 h1q)
        (Q.mul_le_mul_of_nonneg_right hx.1 hx0)
    have hhi : (x * x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) ≤ Q.ofInt (I.hi * I.hi) := by
      rw [← hprod, Q.ofInt_mul]
      exact Q.le_trans (Q.mul_le_mul_of_nonneg_left hx.2 hx0)
        (Q.mul_le_mul_of_nonneg_right hx.2 (Q.le_trans hx0 hx.2))
    exact ⟨hcancel _ _ (by rw [← Q.ofInt_mul]; exact Q.le_trans (Q.ofInt_le_iff.mpr (fdiv_mul_le _ hS)) hlo),
           hcancel _ _ (by rw [← Q.ofInt_mul]; exact Q.le_trans hhi (Q.ofInt_le_iff.mpr (le_cdiv_mul _ hS)))⟩
  · split
    · rename_i h2
      have h2q : Q.ofInt I.hi ≤ (0 : Q) := Q.ofInt_le_iff.mpr h2
      have hx0 : x * Q.ofInt (S : Int) ≤ (0 : Q) := Q.le_trans hx.2 h2q
      have hlo : Q.ofInt (I.hi * I.hi) ≤ (x * x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by
        rw [← hprod, Q.ofInt_mul]
        exact Q.le_trans (Q.mul_le_of_nonpos_left hx.2 h2q)
          (Q.mul_le_of_nonpos_right hx.2 hx0)
      have hhi : (x * x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) ≤ Q.ofInt (I.lo * I.lo) := by
        rw [← hprod, Q.ofInt_mul]
        exact Q.le_trans (Q.mul_le_of_nonpos_left hx.1 hx0)
          (Q.mul_le_of_nonpos_right hx.1 (Q.le_trans hx.1 hx0))
      exact ⟨hcancel _ _ (by rw [← Q.ofInt_mul]; exact Q.le_trans (Q.ofInt_le_iff.mpr (fdiv_mul_le _ hS)) hlo),
             hcancel _ _ (by rw [← Q.ofInt_mul]; exact Q.le_trans hhi (Q.ofInt_le_iff.mpr (le_cdiv_mul _ hS)))⟩
    · refine ⟨Q.mul_nonneg (Q.sq_nonneg x) (Q.le_of_lt hS_pos), ?_⟩
      have hhi : (x * x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) ≤
          Q.ofInt (maxI (I.lo * I.lo) (I.hi * I.hi)) := by
        rw [← hprod, ofInt_maxI, Q.ofInt_mul, Q.ofInt_mul]
        rcases Q.le_total 0 (x * Q.ofInt (S : Int)) with hx0 | hx0
        · exact Q.le_trans (Q.le_trans (Q.mul_le_mul_of_nonneg_left hx.2 hx0)
            (Q.mul_le_mul_of_nonneg_right hx.2 (Q.le_trans hx0 hx.2))) (Q.le_max_right _ _)
        · exact Q.le_trans (Q.le_trans (Q.mul_le_of_nonpos_left hx.1 hx0)
            (Q.mul_le_of_nonpos_right hx.1 (Q.le_trans hx.1 hx0))) (Q.le_max_left _ _)
      exact hcancel _ _ (by rw [← Q.ofInt_mul]; exact Q.le_trans hhi (Q.ofInt_le_iff.mpr (le_cdiv_mul _ hS)))

/-- Reciprocal of a strictly positive `IInt` (`0 < I.lo`) at scale `S`. -/
def invS (S : Nat) (I : IInt) : IInt :=
  ⟨fdiv ((S : Int) * (S : Int)) I.hi.toNat, cdiv ((S : Int) * (S : Int)) I.lo.toNat⟩

theorem invS_mem {S : Nat} (hS : 0 < S) {x : Q} {I : IInt}
    (hpos : 0 < I.lo) (hx : memS S x I) : memS S (Q.inv x) (invS S I) := by
  have hS_pos : (0 : Q) < Q.ofInt (S : Int) := Q.ofInt_pos_iff.mpr (Int.natCast_pos.mpr hS)
  have hxS_pos : (0 : Q) < x * Q.ofInt (S : Int) :=
    Q.lt_of_lt_of_le (Q.ofInt_pos_iff.mpr hpos) hx.1
  have hhi_pos : 0 < I.hi := Q.ofInt_lt_iff.mp (Q.lt_of_lt_of_le hxS_pos hx.2)
  have hlo_nat : 0 < I.lo.toNat := by omega
  have hhi_nat : 0 < I.hi.toNat := by omega
  have hlo_cast : (I.lo.toNat : Int) = I.lo := Int.toNat_of_nonneg (Int.le_of_lt hpos)
  have hhi_cast : (I.hi.toNat : Int) = I.hi := Int.toNat_of_nonneg (Int.le_of_lt hhi_pos)
  have hx_pos : 0 < x := by
    have h1 := Q.div_pos_of_pos hxS_pos hS_pos
    rw [Q.mul_div_cancel (Q.ne_of_gt hS_pos)] at h1; exact h1
  have hx_ne : x ≠ 0 := Q.ne_of_gt hx_pos
  unfold memS invS
  constructor
  · have hf := fdiv_mul_le ((S : Int) * (S : Int)) hhi_nat
    rw [hhi_cast] at hf
    have hf_q : Q.ofInt (fdiv ((S : Int) * (S : Int)) I.hi.toNat) * Q.ofInt I.hi ≤
        Q.ofInt (S : Int) * Q.ofInt (S : Int) := by
      rw [← Q.ofInt_mul, ← Q.ofInt_mul]; exact Q.ofInt_le_iff.mpr hf
    have hnn : (0 : Q) ≤ Q.ofInt (fdiv ((S : Int) * (S : Int)) I.hi.toNat) := by
      apply Q.ofInt_nonneg_iff.mpr
      unfold fdiv
      exact Int.ediv_nonneg (Int.mul_nonneg (Int.natCast_nonneg S) (Int.natCast_nonneg S))
        (Int.natCast_nonneg _)
    have h1 := Q.le_trans (Q.mul_le_mul_of_nonneg_left hx.2 hnn) hf_q
    have h2 := Q.div_le_div_of_pos_right h1 hxS_pos
    have hl : Q.ofInt (fdiv ((S : Int) * (S : Int)) I.hi.toNat) * (x * Q.ofInt (S : Int)) /
        (x * Q.ofInt (S : Int)) = Q.ofInt (fdiv ((S : Int) * (S : Int)) I.hi.toNat) :=
      Q.mul_div_cancel (Q.ne_of_gt hxS_pos)
    have hr : Q.ofInt (S : Int) * Q.ofInt (S : Int) / (x * Q.ofInt (S : Int)) =
        Q.inv x * Q.ofInt (S : Int) := by
      have hS_ne := Q.ne_of_gt hS_pos
      rw [Q.div_eq_mul_inv, Q.inv_mul_rev hx_ne hS_ne,
          ← Q.mul_assoc, Q.mul_assoc (Q.ofInt (S : Int)), Q.mul_inv_cancel hS_ne,
          Q.mul_one, Q.mul_comm]
    rw [hl, hr] at h2; exact h2
  · have hc := le_cdiv_mul ((S : Int) * (S : Int)) hlo_nat
    rw [hlo_cast] at hc
    have hc_q : Q.ofInt (S : Int) * Q.ofInt (S : Int) ≤
        Q.ofInt (cdiv ((S : Int) * (S : Int)) I.lo.toNat) * Q.ofInt I.lo := by
      rw [← Q.ofInt_mul, ← Q.ofInt_mul]; exact Q.ofInt_le_iff.mpr hc
    have hnn : (0 : Q) ≤ Q.ofInt (cdiv ((S : Int) * (S : Int)) I.lo.toNat) := by
      have h0 : (0 : Q) ≤ Q.ofInt (S : Int) * Q.ofInt (S : Int) := Q.sq_nonneg _
      have h1 := Q.le_trans h0 hc_q
      have h2 := Q.div_le_div_of_pos_right h1 (Q.ofInt_pos_iff.mpr hpos)
      rw [Q.zero_div, Q.mul_div_cancel (Q.ne_of_gt (Q.ofInt_pos_iff.mpr hpos))] at h2
      exact h2
    have h1 := Q.le_trans hc_q (Q.mul_le_mul_of_nonneg_left hx.1 hnn)
    have h2 := Q.div_le_div_of_pos_right h1 hxS_pos
    have hr : Q.ofInt (cdiv ((S : Int) * (S : Int)) I.lo.toNat) * (x * Q.ofInt (S : Int)) /
        (x * Q.ofInt (S : Int)) = Q.ofInt (cdiv ((S : Int) * (S : Int)) I.lo.toNat) :=
      Q.mul_div_cancel (Q.ne_of_gt hxS_pos)
    have hl : Q.ofInt (S : Int) * Q.ofInt (S : Int) / (x * Q.ofInt (S : Int)) =
        Q.inv x * Q.ofInt (S : Int) := by
      have hS_ne := Q.ne_of_gt hS_pos
      rw [Q.div_eq_mul_inv, Q.inv_mul_rev hx_ne hS_ne,
          ← Q.mul_assoc, Q.mul_assoc (Q.ofInt (S : Int)), Q.mul_inv_cancel hS_ne,
          Q.mul_one, Q.mul_comm]
    rw [hl, hr] at h2; exact h2

/-- Division `I / J` for `0 < J.lo` at scale `S`. -/
def divS (S : Nat) (I J : IInt) : IInt := mulS S I (invS S J)

theorem divS_mem {S : Nat} (hS : 0 < S) {x y : Q} {I J : IInt}
    (hpos : 0 < J.lo) (hx : memS S x I) (hy : memS S y J) :
    memS S (x / y) (divS S I J) :=
  mulS_mem hS hx (invS_mem hS hpos hy)

/-- Zero-sqrt square-root enclosure at scale `S` using `isqrtBracket`.
For `0 ≤ I.lo` and `y ≥ 0` with `y² = x ∈ I`, certifies `y ∈ sqrtS S I` purely via `r_lo² ≤ x*S² ≤ r_hi²`. -/
def sqrtS (S : Nat) (I : IInt) : IInt :=
  let rLo := (isqrtBracket (I.lo.toNat * S)).1
  let hiProd := I.hi.toNat * S
  let br := isqrtBracket hiProd
  let rHi := if br.1 * br.1 = hiProd then br.1 else br.2
  ⟨(rLo : Int), (rHi : Int)⟩

theorem sqrtS_mem {S : Nat} (hS : 0 < S) {x y : Q} {I : IInt}
    (hnn : 0 ≤ I.lo) (hy : 0 ≤ y) (hsq : y * y = x) (hx : memS S x I) :
    memS S y (sqrtS S I) := by
  have hS_pos : (0 : Q) < Q.ofInt (S : Int) := Q.ofInt_pos_iff.mpr (Int.natCast_pos.mpr hS)
  have hhi_nn : 0 ≤ I.hi := Q.ofInt_le_iff.mp (Q.le_trans (Q.ofInt_nonneg_iff.mpr hnn)
    (Q.le_trans hx.1 hx.2))
  have hlo_cast : (I.lo.toNat : Int) = I.lo := Int.toNat_of_nonneg hnn
  have hhi_cast : (I.hi.toNat : Int) = I.hi := Int.toNat_of_nonneg hhi_nn
  have hyS_nn : 0 ≤ y * Q.ofInt (S : Int) := Q.mul_nonneg hy (Q.le_of_lt hS_pos)
  have hyS_sq : (y * Q.ofInt (S : Int)) * (y * Q.ofInt (S : Int)) =
      (x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by
    rw [← hsq]; grind
  let rLo := (isqrtBracket (I.lo.toNat * S)).1
  have hrLo_sq : rLo * rLo ≤ I.lo.toNat * S := (isqrtBracket_spec (I.lo.toNat * S)).1
  have hrLo_q : Q.ofInt (rLo : Int) * Q.ofInt (rLo : Int) ≤
      (x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by
    rw [← Q.ofInt_mul]
    have h1 : ((rLo : Int) * (rLo : Int)) ≤ I.lo * (S : Int) := by
      rw [← hlo_cast, ← Int.natCast_mul, ← Int.natCast_mul]
      exact Int.ofNat_le.mpr hrLo_sq
    have h2 : Q.ofInt (I.lo * (S : Int)) ≤ (x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) := by
      rw [Q.ofInt_mul]
      exact Q.mul_le_mul_of_nonneg_right hx.1 (Q.le_of_lt hS_pos)
    exact Q.le_trans (Q.ofInt_le_iff.mpr h1) h2
  let hiProd := I.hi.toNat * S
  let br := isqrtBracket hiProd
  let rHi := if br.1 * br.1 = hiProd then br.1 else br.2
  have hrHi_sq : hiProd ≤ rHi * rHi := by
    dsimp only [rHi]
    split
    · rename_i heq; exact Nat.le_of_eq heq.symm
    · exact Nat.le_of_lt (isqrtBracket_spec hiProd).2
  have hrHi_q : (x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) ≤
      Q.ofInt (rHi : Int) * Q.ofInt (rHi : Int) := by
    rw [← Q.ofInt_mul]
    have h1 : I.hi * (S : Int) ≤ (rHi : Int) * (rHi : Int) := by
      rw [← hhi_cast, ← Int.natCast_mul, ← Int.natCast_mul]
      exact Int.ofNat_le.mpr hrHi_sq
    have h2 : (x * Q.ofInt (S : Int)) * Q.ofInt (S : Int) ≤ Q.ofInt (I.hi * (S : Int)) := by
      rw [Q.ofInt_mul]
      exact Q.mul_le_mul_of_nonneg_right hx.2 (Q.le_of_lt hS_pos)
    exact Q.le_trans h2 (Q.ofInt_le_iff.mpr h1)
  unfold memS sqrtS
  exact sqrt_bracket_sound
    (Q.ofInt_nonneg_iff.mpr (Int.natCast_nonneg rLo))
    (Q.ofInt_nonneg_iff.mpr (Int.natCast_nonneg rHi))
    hyS_nn hrLo_q hrHi_q hyS_sq

/-- Extract strict positivity `0 < x` from `0 < I.lo`. -/
theorem memS_pos {S : Nat} (hS : 0 < S) {x : Q} {I : IInt} (hlo : 0 < I.lo) (hx : memS S x I) :
    0 < x := by
  have hS_pos : (0 : Q) < Q.ofInt (S : Int) := Q.ofInt_pos_iff.mpr (Int.natCast_pos.mpr hS)
  have h1 : (0 : Q) < x * Q.ofInt (S : Int) := Q.lt_of_lt_of_le (Q.ofInt_pos_iff.mpr hlo) hx.1
  have h2 := Q.div_pos_of_pos h1 hS_pos
  rw [Q.mul_div_cancel (Q.ne_of_gt hS_pos)] at h2
  exact h2

/-- Extract strict negativity `x < 0` from `I.hi < 0`. -/
theorem memS_neg {S : Nat} (hS : 0 < S) {x : Q} {I : IInt} (hhi : I.hi < 0) (hx : memS S x I) :
    x < 0 := by
  have hS_pos : (0 : Q) < Q.ofInt (S : Int) := Q.ofInt_pos_iff.mpr (Int.natCast_pos.mpr hS)
  have h1 : x * Q.ofInt (S : Int) < (0 : Q) := Q.lt_of_le_of_lt hx.2 (Q.ofInt_lt_iff.mpr hhi)
  have h2 := Q.div_lt_div_of_pos_right h1 hS_pos
  rw [Q.mul_div_cancel (Q.ne_of_gt hS_pos), Q.zero_div] at h2
  exact h2

/-- Extract a rational lower bound `p / q ≤ x` from `p * S ≤ I.lo * q` (`0 < q`). -/
theorem memS_ge_rat {S : Nat} (hS : 0 < S) {x : Q} {I : IInt} {p q : Int}
    (hq : 0 < q) (hle : p * (S : Int) ≤ I.lo * q) (hx : memS S x I) :
    Q.ofInt p / Q.ofInt q ≤ x := by
  have hS_pos : (0 : Q) < Q.ofInt (S : Int) := Q.ofInt_pos_iff.mpr (Int.natCast_pos.mpr hS)
  have hq_pos : (0 : Q) < Q.ofInt q := Q.ofInt_pos_iff.mpr hq
  have h1 : Q.ofInt p * Q.ofInt (S : Int) ≤ Q.ofInt I.lo * Q.ofInt q := by
    rw [← Q.ofInt_mul, ← Q.ofInt_mul]; exact Q.ofInt_le_iff.mpr hle
  have h2 : Q.ofInt I.lo * Q.ofInt q ≤ (x * Q.ofInt (S : Int)) * Q.ofInt q :=
    Q.mul_le_mul_of_nonneg_right hx.1 (Q.le_of_lt hq_pos)
  have h3 : Q.ofInt p * Q.ofInt (S : Int) ≤ (x * Q.ofInt q) * Q.ofInt (S : Int) := by
    have heq : (x * Q.ofInt (S : Int)) * Q.ofInt q = (x * Q.ofInt q) * Q.ofInt (S : Int) := by grind
    rw [heq] at h2; exact Q.le_trans h1 h2
  have h4 := Q.div_le_div_of_pos_right h3 hS_pos
  rw [Q.mul_div_cancel (Q.ne_of_gt hS_pos), Q.mul_div_cancel (Q.ne_of_gt hS_pos)] at h4
  have h5 := Q.div_le_div_of_pos_right h4 hq_pos
  rw [Q.mul_div_cancel (Q.ne_of_gt hq_pos)] at h5
  exact h5

/-- Exact uniform subdivision of `I : IInt` into `m` sub-intervals when `m ∣ (I.hi - I.lo)`. -/
def subdivideS (I : IInt) (m : Nat) : List IInt :=
  let step := (I.hi - I.lo) / (m : Int)
  (List.range m).map (fun (r : Nat) => ⟨I.lo + step * (r : Int), I.lo + step * ((r + 1 : Nat) : Int)⟩)

theorem subdivideS_mem {S : Nat} {x : Q} {I : IInt} {m : Nat}
    (hm : 0 < m) (hdvd : ((I.hi - I.lo) / (m : Int)) * (m : Int) = I.hi - I.lo)
    (hx : memS S x I) :
    ∃ J ∈ subdivideS I m, memS S x J := by
  let step := (I.hi - I.lo) / (m : Int)
  -- Prove by induction on k that if x*S ≤ I.lo + step*(k+1), then ∃ r ≤ k covering x
  have hcov : ∀ k : Nat,
      x * Q.ofInt (S : Int) ≤ Q.ofInt (I.lo + step * ((k + 1 : Nat) : Int)) →
      ∃ r : Nat, r < k + 1 ∧
        Q.ofInt (I.lo + step * (r : Int)) ≤ x * Q.ofInt (S : Int) ∧
        x * Q.ofInt (S : Int) ≤ Q.ofInt (I.lo + step * ((r + 1 : Nat) : Int)) := by
    intro k
    induction k with
    | zero =>
      intro hle
      refine ⟨0, Nat.zero_lt_one, ?_, hle⟩
      have h0 : I.lo + step * ((0 : Nat) : Int) = I.lo := by simp
      rw [h0]; exact hx.1
    | succ k ih =>
      intro hle
      rcases Q.le_total (x * Q.ofInt (S : Int)) (Q.ofInt (I.lo + step * ((k + 1 : Nat) : Int))) with
        hle' | hge'
      · rcases ih hle' with ⟨r, hr, h1, h2⟩
        exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
      · exact ⟨k + 1, Nat.lt_succ_self _, hge', hle⟩
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m' =>
    have hm_eq : I.lo + step * ((m' + 1 : Nat) : Int) = I.hi := by
      change I.lo + ((I.hi - I.lo) / ((m' + 1 : Nat) : Int)) * ((m' + 1 : Nat) : Int) = I.hi
      rw [hdvd]; omega
    rcases hcov m' (hm_eq.symm ▸ hx.2) with ⟨r, hr, h1, h2⟩
    refine ⟨⟨I.lo + step * (r : Int), I.lo + step * ((r + 1 : Nat) : Int)⟩, ?_, h1, h2⟩
    unfold subdivideS
    exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

end IInt

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `sqrt_bracket_sound`: `s = 3/2` with `s² = 9/4 ∈ [(14/10)², (16/10)²]`
gives `14/10 ≤ 3/2 ≤ 16/10`. -/
example : (14 / 10 : Q) ≤ 3 / 2 ∧ (3 / 2 : Q) ≤ 16 / 10 :=
  sqrt_bracket_sound (A := 9 / 4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `unit_dot_sum_pos_of_brackets`: `A = 4, B = 9, sA = 2, sB = 3`,
`N1 = 1, N2 = 1` gives `0 < 1/2 + 1/3`. -/
example : (0 : Q) < (1 : Q) / 2 + 1 / 3 :=
  unit_dot_sum_pos_of_brackets
    (A := 4) (B := 9) (rA := 3 / 2) (RA := 5 / 2) (rB := 5 / 2) (RB := 7 / 2) (l1 := 1) (l2 := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `IInt.sqrtS_mem` at scale `S = 65536`: `y = 3/2` satisfies `y² = 9/4`
and `memS 65536 (3/2) (IInt.sqrtS 65536 ⟨147456, 147456⟩)`. -/
example : memS 65536 (3 / 2 : Q) (IInt.sqrtS 65536 ⟨147456, 147456⟩) :=
  IInt.sqrtS_mem (x := 9 / 4) (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide⟩

end Billiards.Horseshoe
