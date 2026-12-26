/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Exact Rational Numbers (`Q`) for Zero-Dependency No-Slip Billiards

Provides a canonical reduced rational type `Q` with `0 < den` and `Nat.gcd num.natAbs den = 1`,
complete field and ordered-field lemmas, and irrationality of `√2` and `√3` (`sq_ne_two`,
`sq_ne_three`), built purely on Lean 4 core with zero external dependencies.
-/

namespace Billiards.NoSlip

private theorem dvd_of_gcd_one_mul {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : a ∣ b * c) :
    a ∣ c := by
  have h1 : Nat.gcd (a * c) (b * c) = c := by
    rw [Nat.gcd_mul_right, hcop, Nat.one_mul]
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right a c) hdvd

private theorem gcd_div_gcd {a b : Nat} (hd : 0 < b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hd
  have h1 : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have h2 : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have h3 : g * Nat.gcd (a / g) (b / g) = g * 1 := by
    rw [← Nat.gcd_mul_left, h1, h2, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hg_pos h3

/-- Canonical reduced rational number `num / den` with `den > 0` and `gcd(|num|, den) = 1`.
Note that `Nat.gcd 0 den = den`, so `0` uniquely has `den = 1`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
  reduced : Nat.gcd num.natAbs den = 1

namespace Q

theorem ext {a b : Q} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a; cases b; simp only at hn hd; subst hn; subst hd; rfl

instance : DecidableEq Q := fun a b =>
  if h : a.num = b.num ∧ a.den = b.den then
    isTrue (ext h.1 h.2)
  else
    isFalse (fun hab => h ⟨congrArg Q.num hab, congrArg Q.den hab⟩)

/-- Fundamental cross-multiplication characterization of equality in `Q`. -/
theorem eq_iff {a b : Q} : a = b ↔ a.num * (b.den : Int) = b.num * (a.den : Int) := by
  constructor
  · intro h; subst h; rfl
  · intro h
    have habs : a.num.natAbs * b.den = b.num.natAbs * a.den := by
      have h1 := congrArg Int.natAbs h
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    have hda : a.den ∣ b.den := by
      have hdiv : a.den ∣ a.num.natAbs * b.den := ⟨b.num.natAbs, by rw [habs, Nat.mul_comm]⟩
      have hcop : Nat.gcd a.den a.num.natAbs = 1 := by rw [Nat.gcd_comm]; exact a.reduced
      exact dvd_of_gcd_one_mul hcop hdiv
    have hdb : b.den ∣ a.den := by
      have hdiv : b.den ∣ b.num.natAbs * a.den := ⟨a.num.natAbs, by rw [← habs, Nat.mul_comm]⟩
      have hcop : Nat.gcd b.den b.num.natAbs = 1 := by rw [Nat.gcd_comm]; exact b.reduced
      exact dvd_of_gcd_one_mul hcop hdiv
    have hden : a.den = b.den := Nat.dvd_antisymm hda hdb
    have hnum : a.num = b.num := by
      rw [hden] at h
      have hbne : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
      exact Int.eq_of_mul_eq_mul_right hbne h
    exact ext hnum hden

/-- Smart constructor reducing `n / d` to lowest terms. -/
def mk' (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  let g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_dvd_n : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  { num := n / (g : Int)
    den := d / g
    den_pos := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
    reduced := by
      have hn_abs : (n / (g : Int)).natAbs = n.natAbs / g := by
        rw [Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr hg_dvd_n), Int.natAbs_natCast]
      rw [hn_abs]
      exact gcd_div_gcd hd }

/-- Cross-multiplication identity for `mk'`. -/
theorem mk'_spec (n : Int) (d : Nat) (hd : 0 < d) :
    (mk' n d hd).num * (d : Int) = n * ((mk' n d hd).den : Int) := by
  simp only [mk']
  let g := Nat.gcd n.natAbs d
  have hg_dvd_n : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have h1 : (g : Int) * (n / (g : Int)) = n := Int.mul_ediv_cancel' hg_dvd_n
  have h2 : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
  have h2i : (g : Int) * ((d / g : Nat) : Int) = (d : Int) := by
    rw [← Int.natCast_mul, h2]
  grind

/-- Equality criterion between `mk' n d hd` and any `q : Q`. -/
theorem mk'_eq_iff (n : Int) (d : Nat) (hd : 0 < d) (q : Q) :
    mk' n d hd = q ↔ n * (q.den : Int) = q.num * (d : Int) := by
  rw [eq_iff]
  have hspec := mk'_spec n d hd
  have hd_ne : (d : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hmden_ne : ((mk' n d hd).den : Int) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (mk' n d hd).den_pos)
  constructor
  · intro h
    apply Int.eq_of_mul_eq_mul_right hmden_ne
    grind
  · intro h
    apply Int.eq_of_mul_eq_mul_right hd_ne
    grind

theorem mk'_eq_mk' {n1 n2 : Int} {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2) :
    mk' n1 d1 hd1 = mk' n2 d2 hd2 ↔ n1 * (d2 : Int) = n2 * (d1 : Int) := by
  rw [mk'_eq_iff]
  have hspec := mk'_spec n2 d2 hd2
  have hd2_ne : (d2 : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd2)
  have hmden_ne : ((mk' n2 d2 hd2).den : Int) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (mk' n2 d2 hd2).den_pos)
  constructor
  · intro h
    apply Int.eq_of_mul_eq_mul_right hmden_ne
    grind
  · intro h
    apply Int.eq_of_mul_eq_mul_right hd2_ne
    grind

/-- Embed an integer into `Q`. -/
def ofInt (z : Int) : Q :=
  ⟨z, 1, Nat.zero_lt_one, Nat.gcd_one_right z.natAbs⟩

instance (n : Nat) : OfNat Q n := ⟨ofInt (n : Int)⟩

theorem zero_def : (0 : Q) = ofInt 0 := rfl
theorem one_def : (1 : Q) = ofInt 1 := rfl

@[simp] theorem ofInt_num (z : Int) : (ofInt z).num = z := rfl
@[simp] theorem ofInt_den (z : Int) : (ofInt z).den = 1 := rfl
@[simp] theorem zero_num : (0 : Q).num = 0 := rfl
@[simp] theorem zero_den : (0 : Q).den = 1 := rfl
@[simp] theorem one_num : (1 : Q).num = 1 := rfl
@[simp] theorem one_den : (1 : Q).den = 1 := rfl

theorem eq_zero_iff {a : Q} : a = 0 ↔ a.num = 0 := by
  rw [eq_iff]; simp

theorem ne_zero_iff {a : Q} : a ≠ 0 ↔ a.num ≠ 0 := by
  rw [ne_eq, eq_zero_iff]

theorem ofInt_inj {a b : Int} : ofInt a = ofInt b ↔ a = b := by
  rw [eq_iff]; simp

theorem den_eq_one_iff {q : Q} : q.den = 1 ↔ ∃ z : Int, q = ofInt z := by
  constructor
  · intro h; exact ⟨q.num, ext rfl h⟩
  · rintro ⟨z, rfl⟩; rfl

/-- Negation on `Q`. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos, by rw [Int.natAbs_neg]; exact a.reduced⟩

instance : Neg Q := ⟨neg⟩

@[simp] theorem neg_num (a : Q) : (-a).num = -a.num := rfl
@[simp] theorem neg_den (a : Q) : (-a).den = a.den := rfl

/-- Addition on `Q`. -/
def add (a b : Q) : Q :=
  mk' (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

instance : Add Q := ⟨add⟩

/-- Subtraction on `Q`. -/
def sub (a b : Q) : Q := a + (-b)

instance : Sub Q := ⟨sub⟩

/-- Multiplication on `Q`. -/
def mul (a b : Q) : Q :=
  mk' (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

instance : Mul Q := ⟨mul⟩

/-- Multiplicative inverse on `Q` (with `0⁻¹ = 0`). -/
def inv (a : Q) : Q :=
  if h : a.num = 0 then 0
  else if 0 < a.num then
    mk' (a.den : Int) a.num.natAbs (Int.natAbs_pos.mpr h)
  else
    mk' (-(a.den : Int)) a.num.natAbs (Int.natAbs_pos.mpr h)

/-- Division on `Q`. -/
def div (a b : Q) : Q := a * inv b

instance : Div Q := ⟨div⟩

/-- Natural-number power on `Q`. -/
def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow Q Nat Q := ⟨pow⟩

-- ============================================================================
-- Cross-multiplication helper lemmas for operations
-- ============================================================================

theorem add_spec (a b : Q) :
    (a + b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) :=
  mk'_spec _ _ (Nat.mul_pos a.den_pos b.den_pos)

theorem mul_spec (a b : Q) :
    (a * b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * b.num) * ((a * b).den : Int) :=
  mk'_spec _ _ (Nat.mul_pos a.den_pos b.den_pos)

theorem add_eq_iff {a b c : Q} :
    a + b = c ↔ (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) =
      c.num * ((a.den * b.den : Nat) : Int) :=
  mk'_eq_iff _ _ (Nat.mul_pos a.den_pos b.den_pos) _

theorem mul_eq_iff {a b c : Q} :
    a * b = c ↔ (a.num * b.num) * (c.den : Int) =
      c.num * ((a.den * b.den : Nat) : Int) :=
  mk'_eq_iff _ _ (Nat.mul_pos a.den_pos b.den_pos) _

-- ============================================================================
-- Ring & Field Identities
-- ============================================================================

theorem add_comm (a b : Q) : a + b = b + a := by
  change mk' _ _ (Nat.mul_pos a.den_pos b.den_pos) = mk' _ _ (Nat.mul_pos b.den_pos a.den_pos)
  rw [mk'_eq_mk']
  simp only [Int.natCast_mul]
  grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  rw [eq_iff]
  have hab := add_spec a b
  have hbc := add_spec b c
  have habc := add_spec (a + b) c
  have habc2 := add_spec a (b + c)
  have hda : (a.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)
  have hdb : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hdc : (c.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt c.den_pos)
  have hdab : ((a + b).den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (a + b).den_pos)
  have hdbc : ((b + c).den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (b + c).den_pos)
  simp only [Int.natCast_mul] at hab hbc habc habc2
  have hmul :
      ((a + b + c).num * ((a + (b + c)).den : Int) -
       (a + (b + c)).num * ((a + b + c).den : Int)) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((b + c).den : Int)) = 0 := by
    grind
  have hnz : (a.den : Int) * (b.den : Int) * (c.den : Int) * ((a + b).den : Int) * ((b + c).den : Int) ≠ 0 := by
    intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h1
    · rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · rcases Int.mul_eq_zero.mp h2 with h3 | h3
        · rcases Int.mul_eq_zero.mp h3 with h4 | h4
          · exact hda h4
          · exact hdb h4
        · exact hdc h3
      · exact hdab h2
    · exact hdbc h1
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact absurd h0 hnz

theorem zero_add (a : Q) : 0 + a = a := by
  rw [add_eq_iff]; simp

theorem add_zero (a : Q) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  rw [add_eq_iff]; simp; grind

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : Q) : -(-a) = a := by
  rw [eq_iff]; simp

theorem neg_zero : -(0 : Q) = 0 := by
  rw [eq_iff]; simp

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  rw [eq_iff]
  have hab := add_spec a b
  have hna := add_spec (-a) (-b)
  simp only [neg_num, neg_den, Int.natCast_mul] at hab hna ⊢
  have hda : (a.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)
  have hdb : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul :
      ((-(a + b).num) * ((-a + -b).den : Int) - (-a + -b).num * ((a + b).den : Int)) *
      ((a.den : Int) * (b.den : Int)) = 0 := by grind
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hda
    · exact absurd h1 hdb

theorem mul_comm (a b : Q) : a * b = b * a := by
  change mk' _ _ (Nat.mul_pos a.den_pos b.den_pos) = mk' _ _ (Nat.mul_pos b.den_pos a.den_pos)
  rw [mk'_eq_mk']; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  rw [eq_iff]
  have hab := mul_spec a b
  have hbc := mul_spec b c
  have habc := mul_spec (a * b) c
  have habc2 := mul_spec a (b * c)
  have hda : (a.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)
  have hdb : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hdc : (c.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt c.den_pos)
  have hdab : ((a * b).den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (a * b).den_pos)
  have hdbc : ((b * c).den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (b * c).den_pos)
  simp only [Int.natCast_mul] at hab hbc habc habc2
  have hmul :
      ((a * b * c).num * ((a * (b * c)).den : Int) -
       (a * (b * c)).num * ((a * b * c).den : Int)) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((b * c).den : Int)) = 0 := by
    grind
  have hnz : (a.den : Int) * (b.den : Int) * (c.den : Int) * ((a * b).den : Int) * ((b * c).den : Int) ≠ 0 := by
    intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h1
    · rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · rcases Int.mul_eq_zero.mp h2 with h3 | h3
        · rcases Int.mul_eq_zero.mp h3 with h4 | h4
          · exact hda h4
          · exact hdb h4
        · exact hdc h3
      · exact hdab h2
    · exact hdbc h1
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact absurd h0 hnz

theorem one_mul (a : Q) : 1 * a = a := by
  rw [mul_eq_iff]; simp

theorem mul_one (a : Q) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  rw [mul_eq_iff]; simp

theorem mul_zero (a : Q) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  rw [eq_iff]
  have hbc := add_spec b c
  have hab := mul_spec a b
  have hac := mul_spec a c
  have hl := mul_spec a (b + c)
  have hr := add_spec (a * b) (a * c)
  simp only [Int.natCast_mul] at hbc hab hac hl hr
  have hda : (a.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)
  have hdb : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hdc : (c.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt c.den_pos)
  have hdbc : ((b + c).den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (b + c).den_pos)
  have hdab : ((a * b).den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (a * b).den_pos)
  have hdac : ((a * c).den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (a * c).den_pos)
  have hmul :
      ((a * (b + c)).num * ((a * b + a * c).den : Int) -
       (a * b + a * c).num * ((a * (b + c)).den : Int)) *
      ((a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
       ((a * b).den : Int) * ((a * c).den : Int)) = 0 := by grind
  have hnz :
      (a.den : Int) * (b.den : Int) * (c.den : Int) * ((b + c).den : Int) *
      ((a * b).den : Int) * ((a * c).den : Int) ≠ 0 := by
    intro hz
    rcases Int.mul_eq_zero.mp hz with h1 | h1
    · rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · rcases Int.mul_eq_zero.mp h2 with h3 | h3
        · rcases Int.mul_eq_zero.mp h3 with h4 | h4
          · rcases Int.mul_eq_zero.mp h4 with h5 | h5
            · exact hda h5
            · exact hdb h5
          · exact hdc h4
        · exact hdbc h3
      · exact hdab h2
    · exact hdac h1
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · exact absurd h0 hnz

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  rw [eq_iff]
  have hab := mul_spec a b
  have hnab := mul_spec (-a) b
  simp only [neg_num, neg_den, Int.natCast_mul] at hab hnab ⊢
  have hda : (a.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt a.den_pos)
  have hdb : (b.den : Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt b.den_pos)
  have hmul :
      (((-a) * b).num * ((a * b).den : Int) - (-(a * b).num) * (((-a) * b).den : Int)) *
      ((a.den : Int) * (b.den : Int)) = 0 := by grind
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hda
    · exact absurd h1 hdb

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : Q) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  have hnum : a.num ≠ 0 := ne_zero_iff.mp ha
  rw [mul_eq_iff]
  simp only [inv, hnum, ↓reduceDIte, one_num, one_den, Int.one_mul, Int.natCast_mul]
  split
  · rename_i hpos
    have hspec := mk'_spec (a.den : Int) a.num.natAbs (Int.natAbs_pos.mpr hnum)
    have habs : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    rw [habs] at hspec
    grind
  · rename_i hnpos
    have hneg : a.num < 0 := by omega
    have hspec := mk'_spec (-(a.den : Int)) a.num.natAbs (Int.natAbs_pos.mpr hnum)
    have habs : (a.num.natAbs : Int) = -a.num := by omega
    rw [habs] at hspec
    grind

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem div_eq_mul_inv (a b : Q) : a / b = a * inv b := rfl

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hb, mul_one]

theorem div_self {a : Q} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel ha

theorem zero_div (a : Q) : 0 / a = 0 := zero_mul _

theorem inv_one : inv 1 = 1 := by
  have h := mul_inv_cancel (a := (1 : Q)) (by decide)
  rw [one_mul] at h; exact h

theorem div_one (a : Q) : a / 1 = a := by
  rw [div_eq_mul_inv, inv_one, mul_one]

theorem mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  rw [mul_eq_iff, eq_zero_iff, eq_zero_iff]
  simp only [zero_num, zero_den, Int.zero_mul]
  change a.num * b.num * 1 = 0 ↔ _
  rw [Int.mul_one]
  exact Int.mul_eq_zero

theorem add_left_cancel {a b c : Q} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  dsimp at h1
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : Q} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_left_cancel {a b c : Q} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun x => inv a * x) h
  dsimp at h1
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : Q} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem sub_eq_zero {a b : Q} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x + b) h
    dsimp at h1
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  symm; rw [add_eq_iff]; simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  symm; rw [mul_eq_iff]; simp

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  rw [eq_iff]; simp

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  rw [sub_eq_add_neg, ← ofInt_neg, ← ofInt_add]; rfl

theorem inv_mul_rev {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv b * inv a := by
  have hab : a * b ≠ 0 := by intro h; rcases mul_eq_zero.mp h with rfl | rfl <;> contradiction
  apply mul_left_cancel hab
  rw [mul_inv_cancel hab, mul_assoc, ← mul_assoc b, mul_inv_cancel hb, one_mul, mul_inv_cancel ha]

theorem div_mul_div {a b c d : Q} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul_rev hb hd]
  rw [mul_assoc, ← mul_assoc (inv b), mul_comm (inv b) c, mul_assoc c, ← mul_assoc a]
  rw [mul_comm (inv b) (inv d)]

theorem div_add_div_same (a b c : Q) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem div_sub_div_same (a b c : Q) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

theorem mul_div_assoc (a b c : Q) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem pow_zero (a : Q) : a ^ 0 = 1 := rfl
theorem pow_succ (a : Q) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_one (a : Q) : a ^ 1 = a := one_mul a
theorem pow_two (a : Q) : a ^ 2 = a * a := by rw [pow_succ, pow_one]

-- ============================================================================
-- Order on Q
-- ============================================================================

instance : LT Q := ⟨fun a b => a.num * (b.den : Int) < b.num * (a.den : Int)⟩
instance : LE Q := ⟨fun a b => a.num * (b.den : Int) ≤ b.num * (a.den : Int)⟩

instance (a b : Q) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

instance (a b : Q) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

theorem lt_def {a b : Q} : a < b ↔ a.num * (b.den : Int) < b.num * (a.den : Int) := Iff.rfl
theorem le_def {a b : Q} : a ≤ b ↔ a.num * (b.den : Int) ≤ b.num * (a.den : Int) := Iff.rfl

theorem pos_iff {a : Q} : (0 : Q) < a ↔ 0 < a.num := by
  rw [lt_def]; simp

theorem nonneg_iff {a : Q} : (0 : Q) ≤ a ↔ 0 ≤ a.num := by
  rw [le_def]; simp

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rw [eq_iff]; exact Int.le_antisymm h1 h2

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [le_def] at h1 h2 ⊢
  have hda : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have hdb : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  have hdc : (0 : Int) < c.den := Int.natCast_pos.mpr c.den_pos
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hda)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have ha : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by grind
    have hb : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have hc : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
    omega
  exact Int.le_of_mul_le_mul_right h3 hdb

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [le_def] at h1; rw [lt_def] at h2 ⊢
  have hda : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have hdb : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  have hdc : (0 : Int) < c.den := Int.natCast_pos.mpr c.den_pos
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hdc)
  have h2' := Int.mul_lt_mul_of_pos_right h2 hda
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have ha : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by grind
    have hb : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have hc : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdb)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_def] at h1 ⊢; rw [le_def] at h2
  have hda : (0 : Int) < a.den := Int.natCast_pos.mpr a.den_pos
  have hdb : (0 : Int) < b.den := Int.natCast_pos.mpr b.den_pos
  have hdc : (0 : Int) < c.den := Int.natCast_pos.mpr c.den_pos
  have h1' := Int.mul_lt_mul_of_pos_right h1 hdc
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hda)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have ha : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := by grind
    have hb : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by grind
    have hc : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by grind
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdb)

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt (Int.le_of_lt h1) h2

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem ne_of_gt {a b : Q} (h : b < a) : a ≠ b := by
  intro hab; subst hab; exact Int.lt_irrefl _ h

theorem ne_of_lt {a b : Q} (h : a < b) : a ≠ b := by
  intro hab; subst hab; exact Int.lt_irrefl _ h

private theorem int_nonneg_of_mul_pos {x d : Int} (hd : 0 < d) (h : 0 ≤ x * d) : 0 ≤ x := by
  by_cases hge : 0 ≤ x
  · exact hge
  · have hlt : x < 0 := by omega
    have hmul := Int.mul_lt_mul_of_pos_right hlt hd
    rw [Int.zero_mul] at hmul; omega

private theorem int_pos_of_mul_pos {x d : Int} (hd : 0 < d) (h : 0 < x * d) : 0 < x := by
  by_cases hgt : 0 < x
  · exact hgt
  · have hle : x ≤ 0 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hd)
    rw [Int.zero_mul] at hmul; omega

theorem sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  rw [nonneg_iff, le_def]
  have hs := add_spec a (-b)
  simp only [neg_num, neg_den, Int.natCast_mul] at hs
  have hd_pos : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  have hmd_pos : (0 : Int) < ((a + -b).den : Int) := Int.natCast_pos.mpr (a + -b).den_pos
  change 0 ≤ (a + -b).num ↔ _
  constructor
  · intro h
    have h1 : 0 ≤ (a + -b).num * ((a.den : Int) * (b.den : Int)) :=
      Int.mul_nonneg h (Int.le_of_lt hd_pos)
    rw [hs] at h1
    have h2 := int_nonneg_of_mul_pos hmd_pos h1
    grind
  · intro h
    have h1 : 0 ≤ (a.num * (b.den : Int) + -b.num * (a.den : Int)) * ((a + -b).den : Int) :=
      Int.mul_nonneg (by grind) (Int.le_of_lt hmd_pos)
    rw [← hs] at h1
    exact int_nonneg_of_mul_pos hd_pos h1

theorem sub_pos {a b : Q} : 0 < a - b ↔ b < a := by
  rw [pos_iff, lt_def]
  have hs := add_spec a (-b)
  simp only [neg_num, neg_den, Int.natCast_mul] at hs
  have hd_pos : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  have hmd_pos : (0 : Int) < ((a + -b).den : Int) := Int.natCast_pos.mpr (a + -b).den_pos
  change 0 < (a + -b).num ↔ _
  constructor
  · intro h
    have h1 : 0 < (a + -b).num * ((a.den : Int) * (b.den : Int)) := Int.mul_pos h hd_pos
    rw [hs] at h1
    have h2 := int_pos_of_mul_pos hmd_pos h1
    grind
  · intro h
    have h1 : 0 < (a.num * (b.den : Int) + -b.num * (a.den : Int)) * ((a + -b).den : Int) :=
      Int.mul_pos (by grind) hmd_pos
    rw [← hs] at h1
    exact int_pos_of_mul_pos hd_pos h1

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [← sub_nonneg] at h ⊢
  have heq : (b + c) - (a + c) = b - a := by
    rw [sub_eq_add_neg, neg_add, add_assoc, ← add_assoc c, add_comm c (-a), add_assoc (-a),
      add_neg_cancel, add_zero, sub_eq_add_neg]
  rw [heq]; exact h

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [← sub_pos] at h ⊢
  have heq : (b + c) - (a + c) = b - a := by
    rw [sub_eq_add_neg, neg_add, add_assoc, ← add_assoc c, add_comm c (-a), add_assoc (-a),
      add_neg_cancel, add_zero, sub_eq_add_neg]
  rw [heq]; exact h

theorem add_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add_right ha b
  rw [zero_add] at h
  exact lt_trans hb h

theorem add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_right ha b
  rw [zero_add] at h
  exact le_trans hb h

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rw [nonneg_iff] at ha hb ⊢
  have hm := mul_spec a b
  simp only [Int.natCast_mul] at hm
  have hd_pos : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  have hmd_pos : (0 : Int) < ((a * b).den : Int) := Int.natCast_pos.mpr (a * b).den_pos
  have h1 : 0 ≤ (a.num * b.num) * ((a * b).den : Int) :=
    Int.mul_nonneg (Int.mul_nonneg ha hb) (Int.le_of_lt hmd_pos)
  rw [← hm] at h1
  exact int_nonneg_of_mul_pos hd_pos h1

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [pos_iff] at ha hb ⊢
  have hm := mul_spec a b
  simp only [Int.natCast_mul] at hm
  have hd_pos : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  have hmd_pos : (0 : Int) < ((a * b).den : Int) := Int.natCast_pos.mpr (a * b).den_pos
  have h1 : 0 < (a.num * b.num) * ((a * b).den : Int) := Int.mul_pos (Int.mul_pos ha hb) hmd_pos
  rw [← hm] at h1
  exact int_pos_of_mul_pos hd_pos h1

theorem sq_nonneg (a : Q) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      rw [nonneg_iff] at h ⊢; simp; omega
    rw [← neg_mul_neg]
    exact mul_nonneg hneg hneg

theorem sq_pos_of_ne_zero {a : Q} (ha : a ≠ 0) : 0 < a * a := by
  have hnum : a.num ≠ 0 := ne_zero_iff.mp ha
  by_cases h : 0 < a.num
  · exact mul_pos (pos_iff.mpr h) (pos_iff.mpr h)
  · have hneg : 0 < -a := by rw [pos_iff]; simp; omega
    rw [← neg_mul_neg]
    exact mul_pos hneg hneg

theorem inv_pos_of_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  by_cases hgt : 0 < (inv a).num
  · exact pos_iff.mpr hgt
  · have hneg : 0 ≤ -(inv a) := by rw [nonneg_iff]; simp; omega
    have hmul := mul_nonneg (le_of_lt ha) hneg
    rw [mul_neg, mul_inv_cancel hne] at hmul
    rw [nonneg_iff] at hmul; simp at hmul

theorem div_pos_of_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos ha (inv_pos_of_pos hb)

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := by
  rw [← sub_nonneg] at h ⊢
  rw [← mul_sub]
  exact mul_nonneg ha h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : b < c) (ha : 0 < a) : a * b < a * c := by
  rw [← sub_pos] at h ⊢
  rw [← mul_sub]
  exact mul_pos ha h

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem div_le_div_of_pos_right {a b c : Q} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos_of_pos hc))

theorem div_lt_div_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a / c < b / c :=
  mul_lt_mul_of_pos_right h (inv_pos_of_pos hc)

theorem neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  rw [lt_def] at h ⊢; simp only [neg_num, neg_den, Int.neg_mul]; omega

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  rw [le_def] at h ⊢; simp only [neg_num, neg_den, Int.neg_mul]; omega

-- ============================================================================
-- Irrationality of √2 and √3 over Q
-- ============================================================================

/-- No rational number satisfies `q² = 2` (irrationality of `√2`). -/
theorem sq_ne_two (q : Q) : q * q ≠ 2 := by
  intro h
  rw [mul_eq_iff] at h
  have h1 : q.num * q.num = 2 * ((q.den : Int) * (q.den : Int)) := by
    have h' : q.num * q.num * 1 = 2 * ((q.den * q.den : Nat) : Int) := h
    rw [Int.mul_one, Int.natCast_mul] at h'
    exact h'
  have habs : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have h2 := congrArg Int.natAbs h1
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
    exact h2
  have h2n : 2 ∣ q.num.natAbs := by
    have hmod : (q.num.natAbs * q.num.natAbs) % 2 = 0 := by omega
    by_cases hodd : q.num.natAbs % 2 = 1
    · have : (q.num.natAbs * q.num.natAbs) % 2 = 1 := by
        rw [Nat.mul_mod, hodd]
      omega
    · omega
  obtain ⟨k, hk⟩ := h2n
  have h2d : 2 ∣ q.den := by
    have hsq : q.den * q.den = 2 * (k * k) := by
      have : 2 * (q.den * q.den) = 4 * (k * k) := by
        rw [← habs, hk]; grind
      omega
    by_cases hodd : q.den % 2 = 1
    · have : (q.den * q.den) % 2 = 1 := by rw [Nat.mul_mod, hodd]
      omega
    · omega
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2d
  rw [q.reduced] at hgcd
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one hgcd) (by decide)

/-- No rational number satisfies `q² = 3` (irrationality of `√3`). -/
theorem sq_ne_three (q : Q) : q * q ≠ 3 := by
  intro h
  rw [mul_eq_iff] at h
  have h1 : q.num * q.num = 3 * ((q.den : Int) * (q.den : Int)) := by
    have h' : q.num * q.num * 1 = 3 * ((q.den * q.den : Nat) : Int) := h
    rw [Int.mul_one, Int.natCast_mul] at h'
    exact h'
  have habs : q.num.natAbs * q.num.natAbs = 3 * (q.den * q.den) := by
    have h2 := congrArg Int.natAbs h1
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2
    exact h2
  have h3n : 3 ∣ q.num.natAbs := by
    have hmod : (q.num.natAbs * q.num.natAbs) % 3 = 0 := by omega
    have hcases : q.num.natAbs % 3 = 0 ∨ q.num.natAbs % 3 = 1 ∨ q.num.natAbs % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Nat.dvd_of_mod_eq_zero h0
    · have : (q.num.natAbs * q.num.natAbs) % 3 = 1 := by rw [Nat.mul_mod, h1]
      omega
    · have : (q.num.natAbs * q.num.natAbs) % 3 = 1 := by rw [Nat.mul_mod, h2]
      omega
  obtain ⟨k, hk⟩ := h3n
  have h3d : 3 ∣ q.den := by
    have hsq : q.den * q.den = 3 * (k * k) := by
      have : 3 * (q.den * q.den) = 9 * (k * k) := by
        rw [← habs, hk]; grind
      omega
    have hcases : q.den % 3 = 0 ∨ q.den % 3 = 1 ∨ q.den % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Nat.dvd_of_mod_eq_zero h0
    · have : (q.den * q.den) % 3 = 1 := by rw [Nat.mul_mod, h1]
      omega
    · have : (q.den * q.den) % 3 = 1 := by rw [Nat.mul_mod, h2]
      omega
  have hgcd : 3 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h3d
  rw [q.reduced] at hgcd
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one hgcd) (by decide)

-- ============================================================================
-- Lean 4 Core `grind` CommRing / Field Integration
-- ============================================================================

instance : NatCast Q := ⟨fun n => ofInt (n : Int)⟩
instance : IntCast Q := ⟨ofInt⟩
instance : Inv Q := ⟨inv⟩
instance : HMul Nat Q Q := ⟨fun n a => (n : Q) * a⟩
instance : HMul Int Q Q := ⟨fun z a => (z : Q) * a⟩

def zpow (a : Q) : Int → Q
  | Int.ofNat n => a ^ n
  | Int.negSucc n => inv (a ^ (n + 1))

instance : HPow Q Int Q := ⟨zpow⟩

theorem inv_zero : inv 0 = 0 := by
  simp [inv]

theorem inv_inv (a : Q) : inv (inv a) = a := by
  by_cases ha : a = 0
  · subst ha; rw [inv_zero, inv_zero]
  · have hia : inv a ≠ 0 := by
      intro h; have h1 := mul_inv_cancel ha; rw [h, mul_zero] at h1; exact absurd h1 (by decide)
    apply mul_left_cancel hia
    rw [mul_inv_cancel hia, inv_mul_cancel ha]

instance : Lean.Grind.CommRing Q where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero
  pow_zero := pow_zero
  pow_succ := pow_succ
  ofNat_succ := fun n => by
    change ofInt ((n + 1 : Nat) : Int) = ofInt (n : Int) + ofInt 1
    rw [← ofInt_add]; rfl
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := neg_add_cancel
  sub_eq_add_neg := sub_eq_add_neg
  neg_zsmul := fun i a => by
    change ofInt (-i) * a = -(ofInt i * a)
    rw [ofInt_neg, neg_mul]
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => ofInt_neg i
  mul_comm := mul_comm

instance : Lean.Grind.Field Q where
  div_eq_mul_inv := div_eq_mul_inv
  zero_ne_one := by decide
  inv_zero := inv_zero
  mul_inv_cancel := @mul_inv_cancel
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun a n => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact inv_one.symm
      | succ m => rfl
    | negSucc m =>
      change a ^ (m + 1) = inv (inv (a ^ (m + 1)))
      exact (inv_inv _).symm

instance : Lean.Grind.IsCharP Q 0 where
  ofNat_ext_iff := fun {x y} => by
    change ofInt (x : Int) = ofInt (y : Int) ↔ x % 0 = y % 0
    rw [ofInt_inj, Nat.mod_zero, Nat.mod_zero]
    omega

end Q

end Billiards.NoSlip
