/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Explicit 3D Vectors (`Vec3`) and 3×3 Matrices (`Mat3`)

Polymorphic 9-field `Mat3 R` structure (fast kernel reduction, zero `Fin` overhead) with
complete ring, trace, determinant, and rank-1 outer-product algebra over `Q`.
-/

namespace Billiards.NoSlip

/-- 3D column vector over `R`. -/
structure Vec3 (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq

namespace Vec3

def dot {R : Type} [Add R] [Mul R] (u v : Vec3 R) : R :=
  u.x * v.x + u.y * v.y + u.z * v.z

def add {R : Type} [Add R] (u v : Vec3 R) : Vec3 R :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def sub {R : Type} [Sub R] (u v : Vec3 R) : Vec3 R :=
  ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def neg {R : Type} [Neg R] (u : Vec3 R) : Vec3 R :=
  ⟨-u.x, -u.y, -u.z⟩

def smul {R : Type} [Mul R] (a : R) (u : Vec3 R) : Vec3 R :=
  ⟨a * u.x, a * u.y, a * u.z⟩

instance {R : Type} [Add R] : Add (Vec3 R) := ⟨add⟩
instance {R : Type} [Sub R] : Sub (Vec3 R) := ⟨sub⟩
instance {R : Type} [Neg R] : Neg (Vec3 R) := ⟨neg⟩

end Vec3

/-- Explicit 9-field 3×3 matrix over `R`. -/
structure Mat3 (R : Type) where
  m00 : R
  m01 : R
  m02 : R
  m10 : R
  m11 : R
  m12 : R
  m20 : R
  m21 : R
  m22 : R
  deriving DecidableEq

namespace Mat3

def zero {R : Type} [OfNat R 0] : Mat3 R :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def id {R : Type} [OfNat R 0] [OfNat R 1] : Mat3 R :=
  ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def add {R : Type} [Add R] (A B : Mat3 R) : Mat3 R :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m02 + B.m02,
   A.m10 + B.m10, A.m11 + B.m11, A.m12 + B.m12,
   A.m20 + B.m20, A.m21 + B.m21, A.m22 + B.m22⟩

def sub {R : Type} [Sub R] (A B : Mat3 R) : Mat3 R :=
  ⟨A.m00 - B.m00, A.m01 - B.m01, A.m02 - B.m02,
   A.m10 - B.m10, A.m11 - B.m11, A.m12 - B.m12,
   A.m20 - B.m20, A.m21 - B.m21, A.m22 - B.m22⟩

def neg {R : Type} [Neg R] (A : Mat3 R) : Mat3 R :=
  ⟨-A.m00, -A.m01, -A.m02,
   -A.m10, -A.m11, -A.m12,
   -A.m20, -A.m21, -A.m22⟩

def smul {R : Type} [Mul R] (a : R) (A : Mat3 R) : Mat3 R :=
  ⟨a * A.m00, a * A.m01, a * A.m02,
   a * A.m10, a * A.m11, a * A.m12,
   a * A.m20, a * A.m21, a * A.m22⟩

def mul {R : Type} [Add R] [Mul R] (A B : Mat3 R) : Mat3 R :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20,
   A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21,
   A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22,
   A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20,
   A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21,
   A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22,
   A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20,
   A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21,
   A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22⟩

def pow {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1] (A : Mat3 R) : Nat → Mat3 R
  | 0 => id
  | n + 1 => mul (pow A n) A

def tr {R : Type} [Add R] (A : Mat3 R) : R :=
  A.m00 + A.m11 + A.m22

def det {R : Type} [Add R] [Sub R] [Mul R] (A : Mat3 R) : R :=
  A.m00 * (A.m11 * A.m22 - A.m12 * A.m21) -
  A.m01 * (A.m10 * A.m22 - A.m12 * A.m20) +
  A.m02 * (A.m10 * A.m21 - A.m11 * A.m20)

def mulVec {R : Type} [Add R] [Mul R] (A : Mat3 R) (v : Vec3 R) : Vec3 R :=
  ⟨A.m00 * v.x + A.m01 * v.y + A.m02 * v.z,
   A.m10 * v.x + A.m11 * v.y + A.m12 * v.z,
   A.m20 * v.x + A.m21 * v.y + A.m22 * v.z⟩

/-- Rank-1 outer product `p qᵀ`. -/
def outer {R : Type} [Mul R] (p q : Vec3 R) : Mat3 R :=
  ⟨p.x * q.x, p.x * q.y, p.x * q.z,
   p.y * q.x, p.y * q.y, p.y * q.z,
   p.z * q.x, p.z * q.y, p.z * q.z⟩

instance {R : Type} [OfNat R 0] : OfNat (Mat3 R) 0 := ⟨zero⟩
instance {R : Type} [OfNat R 0] [OfNat R 1] : OfNat (Mat3 R) 1 := ⟨id⟩
instance {R : Type} [Add R] : Add (Mat3 R) := ⟨add⟩
instance {R : Type} [Sub R] : Sub (Mat3 R) := ⟨sub⟩
instance {R : Type} [Neg R] : Neg (Mat3 R) := ⟨neg⟩
instance {R : Type} [Add R] [Mul R] : Mul (Mat3 R) := ⟨mul⟩
instance {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1] : HPow (Mat3 R) Nat (Mat3 R) := ⟨pow⟩

instance {R : Type} [Mul R] : HSMul R (Mat3 R) (Mat3 R) := ⟨smul⟩

theorem add_def {R : Type} [Add R] (A B : Mat3 R) : A + B = add A B := rfl
theorem sub_def {R : Type} [Sub R] (A B : Mat3 R) : A - B = sub A B := rfl
theorem neg_def {R : Type} [Neg R] (A : Mat3 R) : -A = neg A := rfl
theorem mul_def {R : Type} [Add R] [Mul R] (A B : Mat3 R) : A * B = mul A B := rfl
theorem smul_def {R : Type} [Mul R] (a : R) (A : Mat3 R) : a • A = smul a A := rfl

-- ============================================================================
-- Algebraic Lemmas for Mat3 Q
-- ============================================================================

theorem add_comm (A B : Mat3 Q) : A + B = B + A := by
  cases A; cases B; simp only [add_def, add]; congr 1 <;> grind

theorem add_assoc (A B C : Mat3 Q) : (A + B) + C = A + (B + C) := by
  cases A; cases B; cases C; simp only [add_def, add]; congr 1 <;> grind

theorem zero_add (A : Mat3 Q) : zero + A = A := by
  cases A; simp only [add_def, add, zero]; congr 1 <;> grind

theorem add_zero (A : Mat3 Q) : A + zero = A := by
  cases A; simp only [add_def, add, zero]; congr 1 <;> grind

theorem sub_self (A : Mat3 Q) : A - A = zero := by
  cases A; simp only [sub_def, sub, zero]; congr 1 <;> grind

theorem sub_eq_zero {A B : Mat3 Q} : A - B = zero ↔ A = B := by
  cases A; cases B
  simp only [sub_def, sub, zero, mk.injEq, Q.sub_eq_zero]

theorem add_sub_cancel (A B : Mat3 Q) : A + B - B = A := by
  cases A; cases B; simp only [add_def, add, sub_def, sub]; congr 1 <;> grind

theorem sub_add_cancel (A B : Mat3 Q) : A - B + B = A := by
  cases A; cases B; simp only [add_def, add, sub_def, sub]; congr 1 <;> grind

theorem mul_assoc (A B C : Mat3 Q) : (A * B) * C = A * (B * C) := by
  cases A; cases B; cases C
  simp only [mul_def, mul]
  congr 1 <;> grind

theorem id_mul (A : Mat3 Q) : id * A = A := by
  cases A; simp only [mul_def, mul, id]; congr 1 <;> grind

theorem mul_id (A : Mat3 Q) : A * id = A := by
  cases A; simp only [mul_def, mul, id]; congr 1 <;> grind

theorem zero_mul (A : Mat3 Q) : zero * A = zero := by
  cases A; simp only [mul_def, mul, zero]; congr 1 <;> grind

theorem mul_zero (A : Mat3 Q) : A * zero = zero := by
  cases A; simp only [mul_def, mul, zero]; congr 1 <;> grind

theorem left_distrib (A B C : Mat3 Q) : A * (B + C) = A * B + A * C := by
  cases A; cases B; cases C
  simp only [mul_def, mul, add_def, add]
  congr 1 <;> grind

theorem right_distrib (A B C : Mat3 Q) : (A + B) * C = A * C + B * C := by
  cases A; cases B; cases C
  simp only [mul_def, mul, add_def, add]
  congr 1 <;> grind

theorem mul_sub (A B C : Mat3 Q) : A * (B - C) = A * B - A * C := by
  cases A; cases B; cases C
  simp only [mul_def, mul, sub_def, sub]
  congr 1 <;> grind

theorem sub_mul (A B C : Mat3 Q) : (A - B) * C = A * C - B * C := by
  cases A; cases B; cases C
  simp only [mul_def, mul, sub_def, sub]
  congr 1 <;> grind

theorem smul_add (a : Q) (A B : Mat3 Q) : a • (A + B) = a • A + a • B := by
  cases A; cases B; simp only [smul_def, smul, add_def, add]; congr 1 <;> grind

theorem smul_sub (a : Q) (A B : Mat3 Q) : a • (A - B) = a • A - a • B := by
  cases A; cases B; simp only [smul_def, smul, sub_def, sub]; congr 1 <;> grind

theorem add_smul (a b : Q) (A : Mat3 Q) : (a + b) • A = a • A + b • A := by
  cases A; simp only [smul_def, smul, add_def, add]; congr 1 <;> grind

theorem sub_smul (a b : Q) (A : Mat3 Q) : (a - b) • A = a • A - b • A := by
  cases A; simp only [smul_def, smul, sub_def, sub]; congr 1 <;> grind

theorem smul_smul (a b : Q) (A : Mat3 Q) : a • (b • A) = (a * b) • A := by
  cases A; simp only [smul_def, smul]; congr 1 <;> grind

theorem one_smul (A : Mat3 Q) : (1 : Q) • A = A := by
  cases A; simp only [smul_def, smul]; congr 1 <;> grind

theorem zero_smul (A : Mat3 Q) : (0 : Q) • A = zero := by
  cases A; simp only [smul_def, smul, zero]; congr 1 <;> grind

theorem smul_zero (a : Q) : a • (zero : Mat3 Q) = zero := by
  simp only [smul_def, smul, zero]; congr 1 <;> grind

theorem smul_mul (a : Q) (A B : Mat3 Q) : (a • A) * B = a • (A * B) := by
  cases A; cases B; simp only [smul_def, smul, mul_def, mul]; congr 1 <;> grind

theorem mul_smul (a : Q) (A B : Mat3 Q) : A * (a • B) = a • (A * B) := by
  cases A; cases B; simp only [smul_def, smul, mul_def, mul]; congr 1 <;> grind

theorem pow_zero (A : Mat3 Q) : A ^ 0 = id := rfl
theorem pow_succ (A : Mat3 Q) (n : Nat) : A ^ (n + 1) = A ^ n * A := rfl
theorem pow_one (A : Mat3 Q) : A ^ 1 = A := id_mul A
theorem pow_two (A : Mat3 Q) : A ^ 2 = A * A := by rw [pow_succ, pow_one]
theorem pow_three (A : Mat3 Q) : A ^ 3 = A * A * A := by rw [pow_succ, pow_two]

theorem pow_add (A : Mat3 Q) (m n : Nat) : A ^ (m + n) = A ^ m * A ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_id]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem id_pow (n : Nat) : (id : Mat3 Q) ^ n = id := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, id_mul]

theorem tr_id : (id : Mat3 Q).tr = 3 := by
  simp only [id, tr]; grind

theorem tr_zero : (zero : Mat3 Q).tr = 0 := by
  simp only [zero, tr]; grind

theorem tr_add (A B : Mat3 Q) : (A + B).tr = A.tr + B.tr := by
  cases A; cases B; simp only [add_def, add, tr]; grind

theorem tr_sub (A B : Mat3 Q) : (A - B).tr = A.tr - B.tr := by
  cases A; cases B; simp only [sub_def, sub, tr]; grind

theorem tr_smul (a : Q) (A : Mat3 Q) : (a • A).tr = a * A.tr := by
  cases A; simp only [smul_def, smul, tr]; grind

theorem tr_mul_comm (A B : Mat3 Q) : (A * B).tr = (B * A).tr := by
  cases A; cases B; simp only [mul_def, mul, tr]; grind

theorem tr_outer (p q : Vec3 Q) : (outer p q).tr = Vec3.dot p q := rfl

theorem outer_mul_outer (p1 q1 p2 q2 : Vec3 Q) :
    outer p1 q1 * outer p2 q2 = (Vec3.dot q1 p2) • outer p1 q2 := by
  cases p1; cases q1; cases p2; cases q2
  simp only [outer, mul_def, mul, smul_def, smul, Vec3.dot]
  congr 1 <;> grind

theorem outer_mulVec (p q w : Vec3 Q) :
    (outer p q).mulVec w = Vec3.smul (Vec3.dot q w) p := by
  cases p; cases q; cases w
  simp only [outer, mulVec, Vec3.smul, Vec3.dot]
  congr 1 <;> grind

theorem det_id : (id : Mat3 Q).det = 1 := by
  simp only [id, det]; grind

theorem det_mul (A B : Mat3 Q) : (A * B).det = A.det * B.det := by
  cases A; cases B
  simp only [mul_def, mul, det]
  grind

/-- Rank-1 matrix determinant identity: `det(a · p qᵀ - I₃) = a · (q · p) - 1`. -/
theorem det_outer_sub_id (a : Q) (p q : Vec3 Q) :
    (a • outer p q - id).det = a * Vec3.dot q p - 1 := by
  cases p; cases q
  simp only [smul_def, smul, outer, sub_def, sub, id, det, Vec3.dot]
  grind

end Mat3

end Billiards.NoSlip
