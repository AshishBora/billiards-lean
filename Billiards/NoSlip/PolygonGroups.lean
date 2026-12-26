/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.ChebyshevNiven

/-!
# Theorem 5: Rational Polygon Velocity Group Rigidity & Exact Finite Groups (`V₄`, `S₄`)

Formalizes the rational cases of the ADE classification of regular `N`-gon no-slip velocity
groups:
- `rectangle_group_finite_iff_one`: for `γ > 0`, both parallel-wall (`c_α = -1`) and
  perpendicular-wall (`c_α = 0`) return maps have finite order iff `γ = 1`.
- `rectGroup24_closed_and_profile`: explicit 24-element group `G_rect(1) ⊂ GL(3, Q)` with
  kernel-verified pairwise distinctness, closure under all 4 rectangle wall generators
  `{R_0, R_90, R_180, R_270}`, and exact element order profile `(1, 9, 8, 6)` for orders
  `(1, 2, 3, 4)` (proving `|G_rect(1)| = 24`, isomorphic to `S₄`).
- Exact quadratic field `QSqrt3` (`a + b√3` over `Q`):
  - `eq_triangle_rational_finite_iff`: for `γ > 0`, the equilateral-triangle two-wall return
    map `triM g` has finite order iff `γ = 1/2 ∨ γ = 2`.
  - `triGroup4_closed_and_word`: at `γ = 1/2`, explicit 4-element group `G_3(1/2) ≅ V₄`
    (pairwise distinct, closed under `{R_0, R_120, R_240}`, order profile `(1, 3)` for orders
    `(1, 2)`, and exact 3-bounce identity `R_240 * R_120 * R_0 = I₃`).
  - `triGroup24_closed_and_profile`: at `γ = 2`, explicit 24-element group `G_3(2) ≅ S₄`
    (pairwise distinct, closed under `{R_0, R_120, R_240}`, exact order profile `(1, 9, 8, 6)`
    for orders `(1, 2, 3, 4)`).
-/

namespace Billiards.NoSlip

/-- Predicate asserting that a 3×3 matrix over `R` has finite multiplicative order. -/
def FiniteOrder {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1] (M : Mat3 R) : Prop :=
  ∃ k, 1 ≤ k ∧ M ^ k = Mat3.id

-- ============================================================================
-- Part 1: Rectangle Rational Rigidity & Exact 24-Element Group G_rect(1) ≅ S₄
-- ============================================================================

/-- **Theorem 5(a) (Rectangle Rational Rigidity):**
For `γ > 0`, both the parallel-wall (`c_α = -1`) and perpendicular-wall (`c_α = 0`)
two-wall return maps of a rectangle have finite order if and only if `γ = 1` (hollow hoop). -/
theorem rectangle_group_finite_iff_one {g : Q} (hg : 0 < g) :
    FiniteOrder (twoWall 0 1 0 (-1) g) ∧ FiniteOrder (twoWall 0 1 1 0 g) ↔ g = 1 := by
  have hstrip := (rational_crystallographic_collapse
    (c1 := 0) (s1 := 1) (c2 := 0) (s2 := -1) (g := g)
    (by decide) (by decide) (by decide) hg).1
  have hcorner := (rational_crystallographic_collapse
    (c1 := 0) (s1 := 1) (c2 := 1) (s2 := 0) (g := g)
    (by decide) (by decide) (by decide) hg).1
  constructor
  · rintro ⟨_, hfin_c⟩
    have hc := hcorner.mp hfin_c
    rcases hc with h1 | h2 | h3
    · have hg0 : g = 0 := by grind
      rw [hg0] at hg; exact absurd hg (by decide)
    · grind
    · have hgneg : g = -(1 / 3) := by grind
      rw [hgneg] at hg; exact absurd hg (by decide)
  · intro hg1
    refine ⟨hstrip.mpr (Or.inl (by grind)), hcorner.mpr (Or.inr (Or.inl (by grind)))⟩

/-- The 4 rectangle wall no-slip collision matrices at `γ = 1`. -/
def rectR0 : Mat3 Q := R_phys 1 0 1
def rectR90 : Mat3 Q := R_phys 0 1 1
def rectR180 : Mat3 Q := R_phys (-1) 0 1
def rectR270 : Mat3 Q := R_phys 0 (-1) 1

def rectGens : List (Mat3 Q) := [rectR0, rectR90, rectR180, rectR270]

private def evalRectWord : List Nat → Mat3 Q
  | [] => Mat3.id
  | 0 :: ws => rectR0 * evalRectWord ws
  | 1 :: ws => rectR90 * evalRectWord ws
  | 2 :: ws => rectR180 * evalRectWord ws
  | _ :: ws => rectR270 * evalRectWord ws

/-- Explicit list of all 24 elements of `G_rect(1) ⊂ GL(3, Q)`. -/
def rectGroup24 : List (Mat3 Q) :=
  ([[], [0], [1], [2], [3], [1, 0], [2, 0], [3, 0],
    [0, 1], [2, 1], [3, 1], [1, 2], [3, 2], [0, 3], [2, 3],
    [0, 1, 0], [2, 1, 0], [3, 1, 0], [1, 2, 0], [3, 2, 0],
    [0, 3, 0], [2, 3, 0], [0, 3, 1], [0, 3, 1, 0]] : List (List Nat)).map evalRectWord

/-- Exact computable multiplicative order (up to 6) of a 3×3 matrix. -/
def matOrderUpTo6 {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1] [DecidableEq R]
    (M : Mat3 R) : Nat :=
  if M = Mat3.id then 1
  else if M ^ 2 = Mat3.id then 2
  else if M ^ 3 = Mat3.id then 3
  else if M ^ 4 = Mat3.id then 4
  else if M ^ 5 = Mat3.id then 5
  else if M ^ 6 = Mat3.id then 6
  else 0

/-- Check pairwise distinctness of a list with `DecidableEq`. -/
def listNodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupB xs

/-- Count elements of a finite group list having exact order `d`. -/
def countOrder {R : Type} [Add R] [Mul R] [OfNat R 0] [OfNat R 1] [DecidableEq R]
    (G : List (Mat3 R)) (d : Nat) : Nat :=
  (G.filter (fun M => decide (matOrderUpTo6 M = d))).length

private def matIntToQ (A : Mat3 Int) : Mat3 Q :=
  ⟨Q.ofInt A.m00, Q.ofInt A.m01, Q.ofInt A.m02,
   Q.ofInt A.m10, Q.ofInt A.m11, Q.ofInt A.m12,
   Q.ofInt A.m20, Q.ofInt A.m21, Q.ofInt A.m22⟩

private theorem matIntToQ_inj {A B : Mat3 Int} (h : matIntToQ A = matIntToQ B) : A = B := by
  cases A; cases B
  simp only [matIntToQ, Mat3.mk.injEq, Q.ofInt_inj] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem matIntToQ_id : matIntToQ Mat3.id = Mat3.id := rfl

private theorem matIntToQ_mul (A B : Mat3 Int) :
    matIntToQ (A * B) = matIntToQ A * matIntToQ B := by
  cases A; cases B
  simp only [matIntToQ, Mat3.mul_def, Mat3.mul, Q.ofInt_add, Q.ofInt_mul]

private theorem matIntToQ_pow (A : Mat3 Int) (n : Nat) :
    matIntToQ (A ^ n) = matIntToQ A ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change matIntToQ (A ^ k * A) = matIntToQ A ^ k * matIntToQ A
    rw [matIntToQ_mul, ih]

private def rectR0Z : Mat3 Int := ⟨-1, 0, 0, 0, 0, 1, 0, 1, 0⟩
private def rectR90Z : Mat3 Int := ⟨0, 0, -1, 0, -1, 0, -1, 0, 0⟩
private def rectR180Z : Mat3 Int := ⟨-1, 0, 0, 0, 0, -1, 0, -1, 0⟩
private def rectR270Z : Mat3 Int := ⟨0, 0, 1, 0, -1, 0, 1, 0, 0⟩

private def rectGensZ : List (Mat3 Int) := [rectR0Z, rectR90Z, rectR180Z, rectR270Z]

private theorem rectR0_eq : matIntToQ rectR0Z = rectR0 := by decide
private theorem rectR90_eq : matIntToQ rectR90Z = rectR90 := by decide
private theorem rectR180_eq : matIntToQ rectR180Z = rectR180 := by decide
private theorem rectR270_eq : matIntToQ rectR270Z = rectR270 := by decide

private theorem rectGensZ_eq : rectGensZ.map matIntToQ = rectGens := by
  simp [rectGensZ, rectGens, rectR0_eq, rectR90_eq, rectR180_eq, rectR270_eq]

private def evalRectWordZ : List Nat → Mat3 Int
  | [] => Mat3.id
  | 0 :: ws => rectR0Z * evalRectWordZ ws
  | 1 :: ws => rectR90Z * evalRectWordZ ws
  | 2 :: ws => rectR180Z * evalRectWordZ ws
  | _ :: ws => rectR270Z * evalRectWordZ ws

private theorem evalRectWordZ_eq (w : List Nat) :
    matIntToQ (evalRectWordZ w) = evalRectWord w := by
  induction w with
  | nil => rfl
  | cons d ws ih =>
    cases d with
    | zero => simp only [evalRectWordZ, evalRectWord, matIntToQ_mul, rectR0_eq, ih]
    | succ d1 =>
      cases d1 with
      | zero => simp only [evalRectWordZ, evalRectWord, matIntToQ_mul, rectR90_eq, ih]
      | succ d2 =>
        cases d2 with
        | zero => simp only [evalRectWordZ, evalRectWord, matIntToQ_mul, rectR180_eq, ih]
        | succ d3 => simp only [evalRectWordZ, evalRectWord, matIntToQ_mul, rectR270_eq, ih]

private def rectGroup24Z : List (Mat3 Int) :=
  ([[], [0], [1], [2], [3], [1, 0], [2, 0], [3, 0],
    [0, 1], [2, 1], [3, 1], [1, 2], [3, 2], [0, 3], [2, 3],
    [0, 1, 0], [2, 1, 0], [3, 1, 0], [1, 2, 0], [3, 2, 0],
    [0, 3, 0], [2, 3, 0], [0, 3, 1], [0, 3, 1, 0]] : List (List Nat)).map evalRectWordZ

private theorem rectGroup24_eq : rectGroup24 = rectGroup24Z.map matIntToQ := by
  unfold rectGroup24 rectGroup24Z
  rw [List.map_map]
  have hfn : (matIntToQ ∘ evalRectWordZ) = evalRectWord := funext evalRectWordZ_eq
  rw [hfn]

private theorem rectGroup24Z_all_facts :
    rectGroup24Z.length = 24 ∧
    listNodupB rectGroup24Z = true ∧
    rectGroup24Z.contains (Mat3.id : Mat3 Int) = true ∧
    (rectGensZ.all (fun g => rectGroup24Z.all (fun m => rectGroup24Z.contains (g * m)))) = true ∧
    countOrder rectGroup24Z 1 = 1 ∧
    countOrder rectGroup24Z 2 = 9 ∧
    countOrder rectGroup24Z 3 = 8 ∧
    countOrder rectGroup24Z 4 = 6 := by
  decide

private theorem listNodupB_map_inj' {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : ∀ x y, f x = f y → x = y) (l : List α) :
    listNodupB (l.map f) = listNodupB l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listNodupB, ih]
    have hmem : (xs.map f).contains (f x) = xs.contains x := by
      clear ih
      induction xs with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.map_cons, List.contains_cons, ihy]
        congr 1
        by_cases h : x = y
        · subst h; simp
        · have hf : f x ≠ f y := fun hfx => h (hinj x y hfx)
          rw [beq_false_of_ne hf, beq_false_of_ne h]
    rw [hmem]

private theorem contains_map_of_contains' {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) (x : α) (h : l.contains x = true) :
    (l.map f).contains (f x) = true := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq]
    rcases h with rfl | hys
    · left; rfl
    · right; exact ih hys

/-- **Theorem 5(b) (`|G_rect(1)| = 24`, `G_rect(1) ≅ S₄`):**
The explicit 24-element list `rectGroup24 ⊂ GL(3, Q)` has length 24, is pairwise distinct,
contains `I₃`, is closed under left multiplication by all 4 rectangle wall generators
`{rectR0, rectR90, rectR180, rectR270}`, and has exact element order profile
`(1, 9, 8, 6)` for orders `(1, 2, 3, 4)`. -/
theorem rectGroup24_closed_and_profile :
    rectGroup24.length = 24 ∧
    listNodupB rectGroup24 = true ∧
    rectGroup24.contains (Mat3.id : Mat3 Q) = true ∧
    (rectGens.all (fun g => rectGroup24.all (fun m => rectGroup24.contains (g * m)))) = true ∧
    countOrder rectGroup24 1 = 1 ∧
    countOrder rectGroup24 2 = 9 ∧
    countOrder rectGroup24 3 = 8 ∧
    countOrder rectGroup24 4 = 6 := by
  rcases rectGroup24Z_all_facts with ⟨hlen, hnodup, hid, hclosed, hc1, hc2, hc3, hc4⟩
  have hord_eq : ∀ m : Mat3 Int, matOrderUpTo6 (matIntToQ m) = matOrderUpTo6 m := by
    intro m
    have hiff : ∀ X : Mat3 Int, matIntToQ X = Mat3.id ↔ X = Mat3.id := fun X =>
      ⟨fun h => matIntToQ_inj (h.trans matIntToQ_id.symm), fun h => by subst h; exact matIntToQ_id⟩
    simp only [matOrderUpTo6, ← matIntToQ_pow, hiff]
  have hcount : ∀ d, countOrder rectGroup24 d = countOrder rectGroup24Z d := by
    intro d
    rw [rectGroup24_eq]
    unfold countOrder
    have hfilt : ∀ l : List (Mat3 Int),
        ((l.map matIntToQ).filter (fun M => decide (matOrderUpTo6 M = d))).length =
          (l.filter (fun m => decide (matOrderUpTo6 m = d))).length := by
      intro l
      induction l with
      | nil => rfl
      | cons m ms ih =>
        simp only [List.map_cons, List.filter_cons, hord_eq m]
        cases decide (matOrderUpTo6 m = d) <;> simp [ih]
    exact hfilt rectGroup24Z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rectGroup24_eq, List.length_map, hlen]
  · rw [rectGroup24_eq, listNodupB_map_inj' matIntToQ (fun _ _ h => matIntToQ_inj h), hnodup]
  · rw [rectGroup24_eq, ← matIntToQ_id]
    exact contains_map_of_contains' matIntToQ rectGroup24Z Mat3.id hid
  · rw [← rectGensZ_eq, rectGroup24_eq, List.all_eq_true]
    intro g hg
    rw [List.mem_map] at hg; rcases hg with ⟨gz, hgz, rfl⟩
    rw [List.all_eq_true]
    intro m hm
    rw [List.mem_map] at hm; rcases hm with ⟨mz, hmz, rfl⟩
    rw [← matIntToQ_mul]
    exact contains_map_of_contains' matIntToQ rectGroup24Z (gz * mz)
      (List.all_eq_true.mp (List.all_eq_true.mp hclosed gz hgz) mz hmz)
  · rw [hcount 1, hc1]
  · rw [hcount 2, hc2]
  · rw [hcount 3, hc3]
  · rw [hcount 4, hc4]

-- ============================================================================
-- Part 2: Exact Quadratic Field Q(√3) & Equilateral Triangle Groups V₄ and S₄
-- ============================================================================

/-- Exact element `a + b√3` of the quadratic field `ℚ(√3)`. -/
structure QSqrt3 where
  a : Q
  b : Q
  deriving DecidableEq

namespace QSqrt3

def ofQ (q : Q) : QSqrt3 := ⟨q, 0⟩
def sqrt3 : QSqrt3 := ⟨0, 1⟩

def add (x y : QSqrt3) : QSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : QSqrt3) : QSqrt3 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : QSqrt3) : QSqrt3 := ⟨-x.a, -x.b⟩
def mul (x y : QSqrt3) : QSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance (n : Nat) : OfNat QSqrt3 n := ⟨ofQ (OfNat.ofNat n)⟩
instance : Add QSqrt3 := ⟨add⟩
instance : Sub QSqrt3 := ⟨sub⟩
instance : Neg QSqrt3 := ⟨neg⟩
instance : Mul QSqrt3 := ⟨mul⟩

theorem add_def (x y : QSqrt3) : x + y = add x y := rfl
theorem sub_def (x y : QSqrt3) : x - y = sub x y := rfl
theorem neg_def (x : QSqrt3) : -x = neg x := rfl
theorem mul_def (x y : QSqrt3) : x * y = mul x y := rfl
theorem zero_def : (0 : QSqrt3) = ofQ 0 := rfl
theorem one_def : (1 : QSqrt3) = ofQ 1 := rfl

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  simp only [ofQ, add_def, add]; rfl

theorem ofQ_sub (p q : Q) : ofQ (p - q) = ofQ p - ofQ q := by
  simp only [ofQ, sub_def, sub]; rfl

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  simp only [ofQ, mul_def, mul]; congr 1 <;> grind

theorem ofQ_inj {p q : Q} : ofQ p = ofQ q ↔ p = q := by
  simp [ofQ]

end QSqrt3

/-- Physical no-slip collision matrix over `ℚ(√3)` for unit normal `(c, s) ∈ ℚ(√3)²`
and rational mass parameter `g ∈ ℚ`. -/
def R_physQS3 (c s : QSqrt3) (g : Q) : Mat3 QSqrt3 :=
  let sc : QSqrt3 := QSqrt3.ofQ (2 / (1 + g))
  let p : Vec3 QSqrt3 := ⟨-s, c, 1⟩
  let q : Vec3 QSqrt3 := ⟨-s, c, QSqrt3.ofQ g⟩
  sc • Mat3.outer p q - Mat3.id

/-- The 3 equilateral-triangle wall collision matrices (`0°`, `120°`, `240°`) over `ℚ(√3)`. -/
def triR0 (g : Q) : Mat3 QSqrt3 := R_physQS3 1 0 g
def triR120 (g : Q) : Mat3 QSqrt3 := R_physQS3 ⟨-(1 / 2), 0⟩ ⟨0, 1 / 2⟩ g
def triR240 (g : Q) : Mat3 QSqrt3 := R_physQS3 ⟨-(1 / 2), 0⟩ ⟨0, -(1 / 2)⟩ g

/-- Equilateral-triangle two-wall return map `M_tri(γ) = R_120(γ) R_0(γ) ∈ GL(3, ℚ(√3))`. -/
def triM (g : Q) : Mat3 QSqrt3 := triR120 g * triR0 g

-- Basic Mat3 QSqrt3 algebraic lemmas needed for the Chebyshev trace induction on triM
private theorem mat3QS3_mul_assoc (A B C : Mat3 QSqrt3) : (A * B) * C = A * (B * C) := by
  cases A; cases B; cases C
  simp only [Mat3.mul_def, Mat3.mul]
  congr 1 <;> (
    simp only [QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul]
    congr 1 <;> grind)

private theorem mat3QS3_id_mul (A : Mat3 QSqrt3) : Mat3.id * A = A := by
  cases A
  simp only [Mat3.mul_def, Mat3.mul, Mat3.id]
  congr 1 <;> (
    rename_i x; cases x
    simp only [QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul,
      QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
    congr 1 <;> grind)

private theorem mat3QS3_mul_id (A : Mat3 QSqrt3) : A * Mat3.id = A := by
  cases A
  simp only [Mat3.mul_def, Mat3.mul, Mat3.id]
  congr 1 <;> (
    rename_i x; cases x
    simp only [QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul,
      QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
    congr 1 <;> grind)

private theorem mat3QS3_left_distrib (A B C : Mat3 QSqrt3) : A * (B + C) = A * B + A * C := by
  cases A; cases B; cases C
  simp only [Mat3.mul_def, Mat3.mul, Mat3.add_def, Mat3.add]
  congr 1 <;> (
    simp only [QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul]
    congr 1 <;> grind)

private theorem mat3QS3_mul_sub (A B C : Mat3 QSqrt3) : A * (B - C) = A * B - A * C := by
  cases A; cases B; cases C
  simp only [Mat3.mul_def, Mat3.mul, Mat3.sub_def, Mat3.sub]
  congr 1 <;> (
    simp only [QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.mul_def, QSqrt3.mul]
    congr 1 <;> grind)

private theorem mat3QS3_mul_smul (a : QSqrt3) (A B : Mat3 QSqrt3) : A * (a • B) = a • (A * B) := by
  cases a; cases A; cases B
  simp only [Mat3.smul_def, Mat3.smul, Mat3.mul_def, Mat3.mul]
  congr 1 <;> (
    simp only [QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul]
    congr 1 <;> grind)

private theorem mat3QS3_pow_add (A : Mat3 QSqrt3) (m n : Nat) : A ^ (m + n) = A ^ m * A ^ n := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (mat3QS3_mul_id _).symm
  | succ k ih =>
    change A ^ (m + k) * A = A ^ m * (A ^ k * A)
    rw [ih, mat3QS3_mul_assoc]

private theorem mat3QS3_tr_add (A B : Mat3 QSqrt3) : (A + B).tr = A.tr + B.tr := by
  cases A; cases B
  simp only [Mat3.add_def, Mat3.add, Mat3.tr, QSqrt3.add_def, QSqrt3.add]
  congr 1 <;> grind

private theorem mat3QS3_tr_sub (A B : Mat3 QSqrt3) : (A - B).tr = A.tr - B.tr := by
  cases A; cases B
  simp only [Mat3.sub_def, Mat3.sub, Mat3.tr, QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub]
  congr 1 <;> grind

private theorem mat3QS3_tr_smul (a : QSqrt3) (A : Mat3 QSqrt3) : (a • A).tr = a * A.tr := by
  cases a; cases A
  simp only [Mat3.smul_def, Mat3.smul, Mat3.tr, QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul]
  congr 1 <;> grind

private theorem triM_tr {g : Q} (hg : 0 < g) :
    (triM g).tr = QSqrt3.ofQ (1 + twoWallParam (-(1 / 2)) g) := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  simp only [triM, triR120, triR0, R_physQS3, twoWallParam, halfAngleCos,
    Mat3.mul_def, Mat3.mul, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul,
    Mat3.outer, Mat3.id, Mat3.tr,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.neg_def, QSqrt3.neg,
    QSqrt3.mul_def, QSqrt3.mul, QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> grind

private theorem triM_sq_tr {g : Q} (hg : 0 < g) :
    (triM g ^ 2).tr =
      QSqrt3.ofQ (1 + (twoWallParam (-(1 / 2)) g * twoWallParam (-(1 / 2)) g - 2)) := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  have hpow2 : triM g ^ 2 = triM g * triM g := by
    change (Mat3.id * triM g) * triM g = triM g * triM g
    rw [mat3QS3_id_mul]
  rw [hpow2]
  simp only [triM, triR120, triR0, R_physQS3, twoWallParam, halfAngleCos,
    Mat3.mul_def, Mat3.mul, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul,
    Mat3.outer, Mat3.id, Mat3.tr,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.neg_def, QSqrt3.neg,
    QSqrt3.mul_def, QSqrt3.mul, QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> grind

/-- Denominator-cleared numerator matrix `N(g) = 2 (1 + g)² · triM(g)` (pure polynomials in `g`). -/
private def triMNum (g : Q) : Mat3 QSqrt3 :=
  ⟨⟨(2 * g - 1) * (1 + g), 0⟩,
   ⟨0, 1 - 5 * g⟩,
   ⟨0, 2 * g * (2 - g)⟩,
   ⟨0, -(1 + g)⟩,
   ⟨2 * g * g - 5 * g - 1, 0⟩,
   ⟨-6 * g * g, 0⟩,
   ⟨0, 2 * (1 + g)⟩,
   ⟨6 * g - 6, 0⟩,
   ⟨2 * g * g - 8 * g + 2, 0⟩⟩

private theorem triM_eq_scaled_num {g : Q} (hg : 0 < g) :
    triM g = QSqrt3.ofQ (1 / (2 * (1 + g) * (1 + g))) • triMNum g := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  simp only [triM, triR120, triR0, R_physQS3, triMNum,
    Mat3.mul_def, Mat3.mul, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul,
    Mat3.outer, Mat3.id,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.neg_def, QSqrt3.neg,
    QSqrt3.mul_def, QSqrt3.mul, QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> (congr 1 <;> grind)

private theorem mat3QS3_smul_mul (a : QSqrt3) (A B : Mat3 QSqrt3) : (a • A) * B = a • (A * B) := by
  cases a; cases A; cases B
  simp only [Mat3.smul_def, Mat3.smul, Mat3.mul_def, Mat3.mul]
  congr 1 <;> (
    simp only [QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul]
    congr 1 <;> grind)

private theorem mat3QS3_smul_smul (a b : QSqrt3) (A : Mat3 QSqrt3) : a • (b • A) = (a * b) • A := by
  cases a; cases b; cases A
  simp only [Mat3.smul_def, Mat3.smul]
  congr 1 <;> (
    simp only [QSqrt3.mul_def, QSqrt3.mul]
    congr 1 <;> grind)

private theorem triMNum_cayley_hamilton (g : Q) :
    let N := triMNum g
    let s := 2 * (1 + g) * (1 + g)
    let c := 6 * g * g - 12 * g
    N * N * N =
      QSqrt3.ofQ c • (N * N) - QSqrt3.ofQ (c * s) • N +
      QSqrt3.ofQ (s * s * s) • (Mat3.id : Mat3 QSqrt3) := by
  intro N s c
  simp only [N, s, c, triMNum,
    Mat3.mul_def, Mat3.mul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub,
    Mat3.smul_def, Mat3.smul, Mat3.id,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.mul_def, QSqrt3.mul,
    QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> (congr 1 <;> grind)

private theorem triM_cayley_hamilton {g : Q} (hg : 0 < g) :
    let M := triM g
    let x := twoWallParam (-(1 / 2)) g
    M ^ 3 = QSqrt3.ofQ (x + 1) • (M ^ 2) - QSqrt3.ofQ (x + 1) • M + Mat3.id := by
  intro M x
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  have hpow2 : M ^ 2 = M * M := by
    change (Mat3.id * M) * M = M * M; rw [mat3QS3_id_mul]
  have hpow3 : M ^ 3 = (M * M) * M := by
    change (M ^ 2) * M = (M * M) * M; rw [hpow2]
  rw [hpow3, hpow2]
  have hM : M = QSqrt3.ofQ (1 / (2 * (1 + g) * (1 + g))) • triMNum g := triM_eq_scaled_num hg
  rw [hM]
  have hN := triMNum_cayley_hamilton g
  dsimp only at hN
  simp only [mat3QS3_smul_mul, mat3QS3_mul_smul, mat3QS3_smul_smul]
  rw [hN]
  generalize triMNum g * triMNum g = N2
  generalize triMNum g = N1
  cases N2; cases N1
  simp only [x, twoWallParam, halfAngleCos,
    Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul, Mat3.id,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.mul_def, QSqrt3.mul,
    QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> (congr 1 <;> grind)

private theorem triM_tr_pow {g : Q} (hg : 0 < g) (n : Nat) :
    (triM g ^ n).tr = QSqrt3.ofQ (1 + evalQ (chebPoly n) (twoWallParam (-(1 / 2)) g)) := by
  let M := triM g
  let x := twoWallParam (-(1 / 2)) g
  have hM3 : M ^ 3 = QSqrt3.ofQ (x + 1) • (M ^ 2) - QSqrt3.ofQ (x + 1) • M + Mat3.id :=
    triM_cayley_hamilton hg
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [evalQ_chebPoly_zero]
      simp only [HPow.hPow, Mat3.pow, Mat3.id, Mat3.tr, QSqrt3.add_def, QSqrt3.add,
        OfNat.ofNat, QSqrt3.ofQ]
      congr 1 <;> grind
    | 1 =>
      have h1 : M ^ 1 = M := mat3QS3_id_mul M
      rw [h1, triM_tr hg, evalQ_chebPoly_one]
    | 2 =>
      rw [triM_sq_tr hg, evalQ_chebPoly_two]
    | m + 3 =>
      have hpow : M ^ (m + 3) = M ^ m * M ^ 3 := mat3QS3_pow_add M m 3
      have hstep : M ^ (m + 3) =
          QSqrt3.ofQ (x + 1) • (M ^ (m + 2)) - QSqrt3.ofQ (x + 1) • (M ^ (m + 1)) + M ^ m := by
        rw [hpow, hM3, mat3QS3_left_distrib, mat3QS3_mul_sub, mat3QS3_mul_smul,
          mat3QS3_mul_smul, mat3QS3_mul_id, ← mat3QS3_pow_add M m 2]
        rfl
      rw [hstep, mat3QS3_tr_add, mat3QS3_tr_sub, mat3QS3_tr_smul, mat3QS3_tr_smul]
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      rw [evalQ_chebPoly_succ_succ (m + 1) x, evalQ_chebPoly_succ_succ m x]
      rw [← QSqrt3.ofQ_mul, ← QSqrt3.ofQ_mul, ← QSqrt3.ofQ_sub, ← QSqrt3.ofQ_add]
      congr 1
      grind

/-- **Theorem 5(c) (Equilateral Triangle Rational Rigidity):**
For `γ > 0`, the equilateral-triangle two-wall return map `triM γ ∈ GL(3, ℚ(√3))`
has finite order if and only if `γ = 1/2` (uniform disk) or `γ = 2`. -/
theorem eq_triangle_rational_finite_iff {g : Q} (hg : 0 < g) :
    FiniteOrder (triM g) ↔ g = 1 / 2 ∨ g = 2 := by
  have h1g_pos : 0 < 1 + g := Q.add_pos (by decide) hg
  have h1g_ne : 1 + g ≠ 0 := Q.ne_of_gt h1g_pos
  constructor
  · rintro ⟨k, hk, hpow⟩
    have htr : (triM g ^ k).tr = QSqrt3.ofQ 3 := by
      rw [hpow]
      simp only [Mat3.id, Mat3.tr, QSqrt3.add_def, QSqrt3.add, OfNat.ofNat, QSqrt3.ofQ]
      congr 1 <;> grind
    rw [triM_tr_pow hg k] at htr
    have htr_q : 1 + evalQ (chebPoly k) (twoWallParam (-(1 / 2)) g) = 3 :=
      QSqrt3.ofQ_inj.mp htr
    let x := twoWallParam (-(1 / 2)) g
    have hroot : evalQ (subConst (chebPoly k) 2) x = 0 := by
      rw [evalQ_subConst]; change evalQ (chebPoly k) x - 2 = 0; grind
    obtain ⟨z, hz⟩ := rational_root_monic (isMonic_subConst (chebPoly_monic k hk) 2) hroot
    -- Bounds -1 < σ < 1 for c_α = -1/2 and g > 0
    have hσ_lo : -1 < halfAngleCos (-(1 / 2)) g := by
      unfold halfAngleCos
      have hnum : -(1 + g) < -(1 / 2) + g := by
        rw [← Q.sub_pos]
        have heq : (-(1 / 2) + g) - -(1 + g) = (1 / 2) + 2 * g := by grind
        rw [heq]; exact Q.add_pos (by decide) (Q.mul_pos (by decide) hg)
      have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
      have hl : -(1 + g) / (1 + g) = -1 := by grind
      rw [hl] at hdiv; exact hdiv
    have hσ_hi : halfAngleCos (-(1 / 2)) g < 1 := by
      unfold halfAngleCos
      have hnum : -(1 / 2) + g < 1 + g := Q.add_lt_add_right (by decide) g
      have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
      rw [Q.div_self h1g_ne] at hdiv; exact hdiv
    have hσ_sq_lt : halfAngleCos (-(1 / 2)) g * halfAngleCos (-(1 / 2)) g < 1 := by
      have h1 : 0 < 1 - halfAngleCos (-(1 / 2)) g := Q.sub_pos.mpr hσ_hi
      have h2 : 0 < 1 + halfAngleCos (-(1 / 2)) g := by
        have h := Q.sub_pos.mpr hσ_lo
        have heq : 1 + halfAngleCos (-(1 / 2)) g = halfAngleCos (-(1 / 2)) g - (-1) := by grind
        rw [heq]; exact h
      have h3 := Q.mul_pos h1 h2
      have heq : (1 - halfAngleCos (-(1 / 2)) g) * (1 + halfAngleCos (-(1 / 2)) g) =
          1 - halfAngleCos (-(1 / 2)) g * halfAngleCos (-(1 / 2)) g := by grind
      rw [heq] at h3; exact Q.sub_pos.mp h3
    have hx_ge : (-2 : Q) ≤ x := by
      rw [← Q.sub_nonneg]
      have heq : x - (-2) = 4 * (halfAngleCos (-(1 / 2)) g * halfAngleCos (-(1 / 2)) g) := by
        dsimp only [x, twoWallParam]; grind
      rw [heq]; exact Q.mul_nonneg (by decide) (Q.sq_nonneg _)
    have hx_lt : x < 2 := by
      rw [← Q.sub_pos]
      have heq : 2 - x = 4 * (1 - halfAngleCos (-(1 / 2)) g * halfAngleCos (-(1 / 2)) g) := by
        dsimp only [x, twoWallParam]; grind
      rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr hσ_sq_lt)
    rw [hz] at hx_ge hx_lt
    have hz_ge : (-2 : Int) ≤ z := by
      rw [Q.le_def] at hx_ge; change (-2 : Int) * 1 ≤ z * 1 at hx_ge; omega
    have hz_lt : z < 2 := by
      rw [Q.lt_def] at hx_lt; change z * 1 < 2 * 1 at hx_lt; omega
    have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · left
      have hsq0 : halfAngleCos (-(1 / 2)) g * halfAngleCos (-(1 / 2)) g = 0 := by
        dsimp only [x, twoWallParam] at hz; change _ = (-2 : Q) at hz; grind
      have hσ0 : halfAngleCos (-(1 / 2)) g = 0 := by
        rcases Q.mul_eq_zero.mp hsq0 with h | h <;> exact h
      unfold halfAngleCos at hσ0; grind
    · right
      have hfac : (2 * halfAngleCos (-(1 / 2)) g - 1) * (2 * halfAngleCos (-(1 / 2)) g + 1) = 0 := by
        dsimp only [x, twoWallParam] at hz; change _ = (-1 : Q) at hz; grind
      rcases Q.mul_eq_zero.mp hfac with hm | hp
      · unfold halfAngleCos at hm; grind
      · exfalso
        have hg0 : g = 0 := by unfold halfAngleCos at hp; grind
        rw [hg0] at hg; exact absurd hg (by decide)
    · exfalso
      have hsq2 : (2 * halfAngleCos (-(1 / 2)) g) * (2 * halfAngleCos (-(1 / 2)) g) = 2 := by
        dsimp only [x, twoWallParam] at hz; change _ = (0 : Q) at hz; grind
      exact Q.sq_ne_two _ hsq2
    · exfalso
      have hsq3 : (2 * halfAngleCos (-(1 / 2)) g) * (2 * halfAngleCos (-(1 / 2)) g) = 3 := by
        dsimp only [x, twoWallParam] at hz; change _ = (1 : Q) at hz; grind
      exact Q.sq_ne_three _ hsq3
  · rintro (rfl | rfl)
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨3, by omega, by decide⟩

-- ============================================================================
-- Part 3: Exact Equilateral Triangle Groups G_3(1/2) ≅ V₄ and G_3(2) ≅ S₄
-- ============================================================================

def triHalfGens : List (Mat3 QSqrt3) := [triR0 (1 / 2), triR120 (1 / 2), triR240 (1 / 2)]

/-- Explicit 4-element group `G_3(1/2) ≅ V₄` over `ℚ(√3)`. -/
def triGroup4 : List (Mat3 QSqrt3) :=
  [Mat3.id, triR0 (1 / 2), triR120 (1 / 2), triR240 (1 / 2)]

/-- **Theorem 5(d) (`|G_3(1/2)| = 4`, `G_3(1/2) ≅ V₄` & Exact 3-Bounce Identity):**
At `γ = 1/2` (uniform solid disk), the 4-element list `triGroup4 ⊂ GL(3, ℚ(√3))` is
pairwise distinct, closed under `{R_0, R_120, R_240}`, has order profile `(1, 3)` for orders
`(1, 2)`, and satisfies the exact 3-bounce identity `R_240 * R_120 * R_0 = I₃`. -/
theorem triGroup4_closed_and_word :
    triGroup4.length = 4 ∧
    listNodupB triGroup4 = true ∧
    triGroup4.contains (Mat3.id : Mat3 QSqrt3) = true ∧
    (triHalfGens.all (fun g => triGroup4.all (fun m => triGroup4.contains (g * m)))) = true ∧
    countOrder triGroup4 1 = 1 ∧
    countOrder triGroup4 2 = 3 ∧
    triR240 (1 / 2) * triR120 (1 / 2) * triR0 (1 / 2) = Mat3.id := by
  decide

def triTwoGens : List (Mat3 QSqrt3) := [triR0 2, triR120 2, triR240 2]

/-- Exact integer element `a + b√3` scaled by `6` (representing `(a + b√3) / 6 ∈ ℚ(√3)`),
enabling fast pure-`Int` kernel verification of `G_3(2) ≅ S₄`. -/
private structure ZSqrt3 where
  a : Int
  b : Int
  deriving DecidableEq

private def z3Add (x y : ZSqrt3) : ZSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
private def z3Mul (x y : ZSqrt3) : ZSqrt3 := ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩
private def z3Div6 (x : ZSqrt3) : ZSqrt3 := ⟨x.a / 6, x.b / 6⟩
private def z3Div6Ok (x : ZSqrt3) : Bool := decide (x.a % 6 = 0 ∧ x.b % 6 = 0)

private def z3ToQS3 (x : ZSqrt3) : QSqrt3 :=
  ⟨Q.mk' x.a 6 (by decide), Q.mk' x.b 6 (by decide)⟩

private theorem z3ToQS3_inj {x y : ZSqrt3} (h : z3ToQS3 x = z3ToQS3 y) : x = y := by
  cases x; cases y
  simp only [z3ToQS3, QSqrt3.mk.injEq, Q.mk'_eq_mk'] at h
  rcases h with ⟨ha, hb⟩
  congr 1 <;> omega

private def mat6Id : Mat3 ZSqrt3 :=
  ⟨⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩⟩

private def mat6RawMul (A B : Mat3 ZSqrt3) : Mat3 ZSqrt3 :=
  let dot (x1 x2 x3 y1 y2 y3 : ZSqrt3) : ZSqrt3 :=
    z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)
  ⟨dot A.m00 A.m01 A.m02 B.m00 B.m10 B.m20,
   dot A.m00 A.m01 A.m02 B.m01 B.m11 B.m21,
   dot A.m00 A.m01 A.m02 B.m02 B.m12 B.m22,
   dot A.m10 A.m11 A.m12 B.m00 B.m10 B.m20,
   dot A.m10 A.m11 A.m12 B.m01 B.m11 B.m21,
   dot A.m10 A.m11 A.m12 B.m02 B.m12 B.m22,
   dot A.m20 A.m21 A.m22 B.m00 B.m10 B.m20,
   dot A.m20 A.m21 A.m22 B.m01 B.m11 B.m21,
   dot A.m20 A.m21 A.m22 B.m02 B.m12 B.m22⟩

private def mat6Mul (A B : Mat3 ZSqrt3) : Mat3 ZSqrt3 :=
  let C := mat6RawMul A B
  ⟨z3Div6 C.m00, z3Div6 C.m01, z3Div6 C.m02,
   z3Div6 C.m10, z3Div6 C.m11, z3Div6 C.m12,
   z3Div6 C.m20, z3Div6 C.m21, z3Div6 C.m22⟩

private def mat6Div6Ok (A B : Mat3 ZSqrt3) : Bool :=
  let C := mat6RawMul A B
  z3Div6Ok C.m00 && z3Div6Ok C.m01 && z3Div6Ok C.m02 &&
  z3Div6Ok C.m10 && z3Div6Ok C.m11 && z3Div6Ok C.m12 &&
  z3Div6Ok C.m20 && z3Div6Ok C.m21 && z3Div6Ok C.m22

private def mat6ToQS3 (A : Mat3 ZSqrt3) : Mat3 QSqrt3 :=
  ⟨z3ToQS3 A.m00, z3ToQS3 A.m01, z3ToQS3 A.m02,
   z3ToQS3 A.m10, z3ToQS3 A.m11, z3ToQS3 A.m12,
   z3ToQS3 A.m20, z3ToQS3 A.m21, z3ToQS3 A.m22⟩

private theorem mat6ToQS3_inj {A B : Mat3 ZSqrt3} (h : mat6ToQS3 A = mat6ToQS3 B) : A = B := by
  cases A; cases B
  simp only [mat6ToQS3, Mat3.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [z3ToQS3_inj h0, z3ToQS3_inj h1, z3ToQS3_inj h2, z3ToQS3_inj h3, z3ToQS3_inj h4,
      z3ToQS3_inj h5, z3ToQS3_inj h6, z3ToQS3_inj h7, z3ToQS3_inj h8]

private theorem q_mk'_eq_div6 (n : Int) : Q.mk' n 6 (by decide) = Q.ofInt n / 6 := by
  apply Q.mul_right_cancel (c := (6 : Q)) (by decide)
  rw [Q.div_mul_cancel (by decide)]
  rw [Q.mul_eq_iff]
  have h1 := Q.mk'_spec n 6 (by decide)
  change (Q.mk' n 6 (by decide)).num * 6 * 1 = n * (((Q.mk' n 6 (by decide)).den * 1 : Nat) : Int)
  grind

private theorem z3_dot_div6 (x1 x2 x3 y1 y2 y3 : ZSqrt3)
    (hok : z3Div6Ok (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)) = true) :
    z3ToQS3 (z3Div6 (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3))) =
      z3ToQS3 x1 * z3ToQS3 y1 + z3ToQS3 x2 * z3ToQS3 y2 + z3ToQS3 x3 * z3ToQS3 y3 := by
  simp only [z3Div6Ok, decide_eq_true_eq] at hok
  rcases hok with ⟨ha, hb⟩
  have ha6 : (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).a / 6 * 6 =
      (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).a := by omega
  have hb6 : (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).b / 6 * 6 =
      (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).b := by omega
  have haq : Q.ofInt ((z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).a / 6) * 6 =
      Q.ofInt (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).a := by
    change Q.ofInt _ * Q.ofInt 6 = _
    rw [← Q.ofInt_mul]; exact congrArg Q.ofInt ha6
  have hbq : Q.ofInt ((z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).b / 6) * 6 =
      Q.ofInt (z3Add (z3Add (z3Mul x1 y1) (z3Mul x2 y2)) (z3Mul x3 y3)).b := by
    change Q.ofInt _ * Q.ofInt 6 = _
    rw [← Q.ofInt_mul]; exact congrArg Q.ofInt hb6
  simp only [z3ToQS3, z3Div6, QSqrt3.add_def, QSqrt3.add, QSqrt3.mul_def, QSqrt3.mul,
    q_mk'_eq_div6, z3Add, z3Mul]
  simp only [z3Add, z3Mul, Q.ofInt_add, Q.ofInt_mul] at haq hbq
  have h3 : Q.ofInt 3 = (3 : Q) := rfl
  rw [h3] at haq
  congr 1
  · grind
  · grind

private theorem mat6ToQS3_mul (A B : Mat3 ZSqrt3) (hok : mat6Div6Ok A B = true) :
    mat6ToQS3 (mat6Mul A B) = mat6ToQS3 A * mat6ToQS3 B := by
  simp only [mat6Div6Ok, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  simp only [mat6ToQS3, mat6Mul, mat6RawMul, Mat3.mul_def, Mat3.mul]
  congr 1
  · exact z3_dot_div6 _ _ _ _ _ _ h0
  · exact z3_dot_div6 _ _ _ _ _ _ h1
  · exact z3_dot_div6 _ _ _ _ _ _ h2
  · exact z3_dot_div6 _ _ _ _ _ _ h3
  · exact z3_dot_div6 _ _ _ _ _ _ h4
  · exact z3_dot_div6 _ _ _ _ _ _ h5
  · exact z3_dot_div6 _ _ _ _ _ _ h6
  · exact z3_dot_div6 _ _ _ _ _ _ h7
  · exact z3_dot_div6 _ _ _ _ _ _ h8

private def tri2Gen0Z : Mat3 ZSqrt3 :=
  ⟨⟨-6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩⟩
private def tri2Gen1Z : Mat3 ZSqrt3 :=
  ⟨⟨-3, 0⟩, ⟨0, 1⟩, ⟨0, -4⟩, ⟨0, 1⟩, ⟨-5, 0⟩, ⟨-4, 0⟩, ⟨0, -2⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩
private def tri2Gen2Z : Mat3 ZSqrt3 :=
  ⟨⟨-3, 0⟩, ⟨0, -1⟩, ⟨0, 4⟩, ⟨0, -1⟩, ⟨-5, 0⟩, ⟨-4, 0⟩, ⟨0, 2⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩

private def tri2GensZ : List (Mat3 ZSqrt3) := [tri2Gen0Z, tri2Gen1Z, tri2Gen2Z]

private theorem tri2GensZ_eq : tri2GensZ.map mat6ToQS3 = triTwoGens := by decide

private theorem mat6Id_eq : mat6ToQS3 mat6Id = Mat3.id := by decide

private def evalTri2WordZ : List Nat → Mat3 ZSqrt3
  | [] => mat6Id
  | 0 :: ws => mat6Mul tri2Gen0Z (evalTri2WordZ ws)
  | 1 :: ws => mat6Mul tri2Gen1Z (evalTri2WordZ ws)
  | _ :: ws => mat6Mul tri2Gen2Z (evalTri2WordZ ws)

private def triGroup24Z : List (Mat3 ZSqrt3) :=
  ([[], [0], [1], [2], [1, 0], [2, 0], [0, 1], [2, 1], [0, 2], [1, 2],
    [0, 1, 0], [2, 1, 0], [0, 2, 0], [1, 2, 0], [2, 0, 1], [0, 2, 1],
    [1, 2, 1], [1, 0, 2], [0, 1, 2], [2, 0, 1, 0], [0, 2, 1, 0],
    [1, 2, 1, 0], [1, 0, 2, 0], [0, 1, 2, 0]] : List (List Nat)).map evalTri2WordZ

/-- Explicit 24-element group `G_3(2) ≅ S₄` over `ℚ(√3)`. -/
def triGroup24 : List (Mat3 QSqrt3) := triGroup24Z.map mat6ToQS3

private def mat6Pow (A : Mat3 ZSqrt3) : Nat → Mat3 ZSqrt3
  | 0 => mat6Id
  | n + 1 => mat6Mul (mat6Pow A n) A

private def mat6OrderUpTo6 (M : Mat3 ZSqrt3) : Nat :=
  if M = mat6Id then 1
  else if mat6Pow M 2 = mat6Id then 2
  else if mat6Pow M 3 = mat6Id then 3
  else if mat6Pow M 4 = mat6Id then 4
  else if mat6Pow M 5 = mat6Id then 5
  else if mat6Pow M 6 = mat6Id then 6
  else 0

private def countOrder6 (G : List (Mat3 ZSqrt3)) (d : Nat) : Nat :=
  (G.filter (fun M => decide (mat6OrderUpTo6 M = d))).length

private theorem triGroup24Z_all_facts :
    triGroup24Z.length = 24 ∧
    listNodupB triGroup24Z = true ∧
    triGroup24Z.contains mat6Id = true ∧
    (tri2GensZ.all (fun g => triGroup24Z.all (fun m =>
      mat6Div6Ok g m && triGroup24Z.contains (mat6Mul g m)))) = true ∧
    (triGroup24Z.all (fun m =>
      mat6Div6Ok mat6Id m &&
      mat6Div6Ok (mat6Pow m 1) m &&
      mat6Div6Ok (mat6Pow m 2) m &&
      mat6Div6Ok (mat6Pow m 3) m &&
      mat6Div6Ok (mat6Pow m 4) m &&
      mat6Div6Ok (mat6Pow m 5) m)) = true ∧
    countOrder6 triGroup24Z 1 = 1 ∧
    countOrder6 triGroup24Z 2 = 9 ∧
    countOrder6 triGroup24Z 3 = 8 ∧
    countOrder6 triGroup24Z 4 = 6 := by
  decide

private theorem listNodupB_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hinj : ∀ x y, f x = f y → x = y) (l : List α) :
    listNodupB (l.map f) = listNodupB l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listNodupB, ih]
    have hmem : (xs.map f).contains (f x) = xs.contains x := by
      clear ih
      induction xs with
      | nil => rfl
      | cons y ys ihy =>
        simp only [List.map_cons, List.contains_cons, ihy]
        congr 1
        by_cases h : x = y
        · subst h; simp
        · have hf : f x ≠ f y := fun hfx => h (hinj x y hfx)
          have hb1 : (f x == f y) = false := beq_false_of_ne hf
          have hb2 : (x == y) = false := beq_false_of_ne h
          rw [hb1, hb2]
    rw [hmem]

private theorem contains_map_of_contains {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) (x : α) (h : l.contains x = true) :
    (l.map f).contains (f x) = true := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq]
    rcases h with rfl | hys
    · left; rfl
    · right; exact ih hys

/-- **Theorem 5(e) (`|G_3(2)| = 24`, `G_3(2) ≅ S₄`):**
At `γ = 2`, the explicit 24-element list `triGroup24 ⊂ GL(3, ℚ(√3))` has length 24, is
pairwise distinct, contains `I₃`, is closed under left multiplication by `{R_0, R_120, R_240}`,
and has exact element order profile `(1, 9, 8, 6)` for orders `(1, 2, 3, 4)`. -/
theorem triGroup24_closed_and_profile :
    triGroup24.length = 24 ∧
    listNodupB triGroup24 = true ∧
    triGroup24.contains (Mat3.id : Mat3 QSqrt3) = true ∧
    (triTwoGens.all (fun g => triGroup24.all (fun m => triGroup24.contains (g * m)))) = true ∧
    countOrder triGroup24 1 = 1 ∧
    countOrder triGroup24 2 = 9 ∧
    countOrder triGroup24 3 = 8 ∧
    countOrder triGroup24 4 = 6 := by
  rcases triGroup24Z_all_facts with ⟨hlen, hnodup, hid, hclosed, hpowok, hc1, hc2, hc3, hc4⟩
  have hord_eq : ∀ m ∈ triGroup24Z, matOrderUpTo6 (mat6ToQS3 m) = mat6OrderUpTo6 m := by
    intro m hm
    have hok := List.all_eq_true.mp hpowok m hm
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    have hp1 : mat6ToQS3 (mat6Pow m 1) = mat6ToQS3 m ^ 1 := by
      change mat6ToQS3 (mat6Mul mat6Id m) = Mat3.id * mat6ToQS3 m
      rw [mat6ToQS3_mul mat6Id m h0, mat6Id_eq]
    have hp2 : mat6ToQS3 (mat6Pow m 2) = mat6ToQS3 m ^ 2 := by
      change mat6ToQS3 (mat6Mul (mat6Pow m 1) m) = (mat6ToQS3 m ^ 1) * mat6ToQS3 m
      rw [mat6ToQS3_mul _ m h1, hp1]
    have hp3 : mat6ToQS3 (mat6Pow m 3) = mat6ToQS3 m ^ 3 := by
      change mat6ToQS3 (mat6Mul (mat6Pow m 2) m) = (mat6ToQS3 m ^ 2) * mat6ToQS3 m
      rw [mat6ToQS3_mul _ m h2, hp2]
    have hp4 : mat6ToQS3 (mat6Pow m 4) = mat6ToQS3 m ^ 4 := by
      change mat6ToQS3 (mat6Mul (mat6Pow m 3) m) = (mat6ToQS3 m ^ 3) * mat6ToQS3 m
      rw [mat6ToQS3_mul _ m h3, hp3]
    have hp5 : mat6ToQS3 (mat6Pow m 5) = mat6ToQS3 m ^ 5 := by
      change mat6ToQS3 (mat6Mul (mat6Pow m 4) m) = (mat6ToQS3 m ^ 4) * mat6ToQS3 m
      rw [mat6ToQS3_mul _ m h4, hp4]
    have hp6 : mat6ToQS3 (mat6Pow m 6) = mat6ToQS3 m ^ 6 := by
      change mat6ToQS3 (mat6Mul (mat6Pow m 5) m) = (mat6ToQS3 m ^ 5) * mat6ToQS3 m
      rw [mat6ToQS3_mul _ m h5, hp5]
    have hiff : ∀ X : Mat3 ZSqrt3, mat6ToQS3 X = Mat3.id ↔ X = mat6Id := fun X =>
      ⟨fun h => mat6ToQS3_inj (h.trans mat6Id_eq.symm), fun h => by subst h; exact mat6Id_eq⟩
    simp only [matOrderUpTo6, mat6OrderUpTo6, ← hp2, ← hp3, ← hp4, ← hp5, ← hp6, hiff]
  have hcount : ∀ d, countOrder triGroup24 d = countOrder6 triGroup24Z d := by
    intro d
    unfold countOrder countOrder6 triGroup24
    have hfilt : ∀ l : List (Mat3 ZSqrt3),
        (∀ m ∈ l, matOrderUpTo6 (mat6ToQS3 m) = mat6OrderUpTo6 m) →
        ((l.map mat6ToQS3).filter (fun M => decide (matOrderUpTo6 M = d))).length =
          (l.filter (fun m => decide (mat6OrderUpTo6 m = d))).length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons m ms ih =>
        intro hall
        have hm := hall m (List.mem_cons_self ..)
        have hms := ih (fun x hx => hall x (List.mem_cons_of_mem m hx))
        simp only [List.map_cons, List.filter_cons, hm]
        cases decide (mat6OrderUpTo6 m = d) <;> simp [hms]
    exact hfilt triGroup24Z hord_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [triGroup24, hlen]
  · rw [triGroup24, listNodupB_map_inj mat6ToQS3 (fun _ _ h => mat6ToQS3_inj h), hnodup]
  · rw [← mat6Id_eq]; exact contains_map_of_contains mat6ToQS3 triGroup24Z mat6Id hid
  · rw [← tri2GensZ_eq, List.all_eq_true]
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨gz, hgz, rfl⟩
    rw [List.all_eq_true]
    intro m hm
    rw [triGroup24, List.mem_map] at hm
    rcases hm with ⟨mz, hmz, rfl⟩
    have hcl := List.all_eq_true.mp (List.all_eq_true.mp hclosed gz hgz) mz hmz
    simp only [Bool.and_eq_true] at hcl
    rw [← mat6ToQS3_mul gz mz hcl.1]
    exact contains_map_of_contains mat6ToQS3 triGroup24Z (mat6Mul gz mz) hcl.2
  · rw [hcount 1, hc1]
  · rw [hcount 2, hc2]
  · rw [hcount 3, hc3]
  · rw [hcount 4, hc4]

/-! ## Section 4: Non-Vacuous 120° Wedge (`c_α = +1/2`) over `ℚ(√3)` -/

/-- Wall collision matrix at `60°` (`n = (1/2, √3/2)`) over `ℚ(√3)`. Together with `triR0`
(`n = (1, 0)`), these form a genuine `120°` interior wedge with normal dot product `c_α = 1/2`. -/
def wedge120R60 (g : Q) : Mat3 QSqrt3 := R_physQS3 ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ g

/-- Two-wall return map `M_{120°}(γ) = R_{60°}(γ) R_{0°}(γ) ∈ GL(3, ℚ(√3))` for the `120°` wedge. -/
def wedge120M (g : Q) : Mat3 QSqrt3 := wedge120R60 g * triR0 g

private def wedge120MNum (g : Q) : Mat3 QSqrt3 :=
  ⟨⟨2 * g * g + g - 1, 0⟩,
   ⟨0, -1 - 3 * g⟩,
   ⟨0, -2 * g * g⟩,
   ⟨0, 1 + g⟩,
   ⟨2 * g * g + 3 * g - 1, 0⟩,
   ⟨-4 * g - 2 * g * g, 0⟩,
   ⟨0, 2 + 2 * g⟩,
   ⟨2 * g - 2, 0⟩,
   ⟨2 * g * g + 2, 0⟩⟩

private theorem wedge120M_tr {g : Q} (hg : 0 < g) :
    (wedge120M g).tr = QSqrt3.ofQ (1 + twoWallParam (1 / 2) g) := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  simp only [wedge120M, wedge120R60, triR0, R_physQS3, twoWallParam, halfAngleCos,
    Mat3.mul_def, Mat3.mul, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul,
    Mat3.outer, Mat3.id, Mat3.tr,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.neg_def, QSqrt3.neg,
    QSqrt3.mul_def, QSqrt3.mul, QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> grind

private theorem wedge120M_sq_tr {g : Q} (hg : 0 < g) :
    (wedge120M g ^ 2).tr =
      QSqrt3.ofQ (1 + (twoWallParam (1 / 2) g * twoWallParam (1 / 2) g - 2)) := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  have hpow2 : wedge120M g ^ 2 = wedge120M g * wedge120M g := by
    change (Mat3.id * wedge120M g) * wedge120M g = wedge120M g * wedge120M g
    rw [mat3QS3_id_mul]
  rw [hpow2]
  simp only [wedge120M, wedge120R60, triR0, R_physQS3, twoWallParam, halfAngleCos,
    Mat3.mul_def, Mat3.mul, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul,
    Mat3.outer, Mat3.id, Mat3.tr,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.neg_def, QSqrt3.neg,
    QSqrt3.mul_def, QSqrt3.mul, QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> grind

private theorem wedge120M_eq_scaled_num {g : Q} (hg : 0 < g) :
    wedge120M g = QSqrt3.ofQ (1 / (2 * (1 + g) * (1 + g))) • wedge120MNum g := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  simp only [wedge120M, wedge120R60, triR0, R_physQS3, wedge120MNum,
    Mat3.mul_def, Mat3.mul, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul,
    Mat3.outer, Mat3.id,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.neg_def, QSqrt3.neg,
    QSqrt3.mul_def, QSqrt3.mul, QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> (congr 1 <;> grind)

private theorem wedge120MNum_cayley_hamilton (g : Q) :
    let N := wedge120MNum g
    let s := 2 * (1 + g) * (1 + g)
    let c := 6 * g * g + 4 * g
    N * N * N =
      QSqrt3.ofQ c • (N * N) - QSqrt3.ofQ (c * s) • N +
      QSqrt3.ofQ (s * s * s) • (Mat3.id : Mat3 QSqrt3) := by
  intro N s c
  simp only [N, s, c, wedge120MNum,
    Mat3.mul_def, Mat3.mul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub,
    Mat3.smul_def, Mat3.smul, Mat3.id,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.mul_def, QSqrt3.mul,
    QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> (congr 1 <;> grind)

private theorem wedge120M_cayley_hamilton {g : Q} (hg : 0 < g) :
    let M := wedge120M g
    let x := twoWallParam (1 / 2) g
    M ^ 3 = QSqrt3.ofQ (x + 1) • (M ^ 2) - QSqrt3.ofQ (x + 1) • M + Mat3.id := by
  intro M x
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  have hpow2 : M ^ 2 = M * M := by
    change (Mat3.id * M) * M = M * M; rw [mat3QS3_id_mul]
  have hpow3 : M ^ 3 = (M * M) * M := by
    change (M ^ 2) * M = (M * M) * M; rw [hpow2]
  rw [hpow3, hpow2]
  have hM : M = QSqrt3.ofQ (1 / (2 * (1 + g) * (1 + g))) • wedge120MNum g :=
    wedge120M_eq_scaled_num hg
  rw [hM]
  have hN := wedge120MNum_cayley_hamilton g
  dsimp only at hN
  simp only [mat3QS3_smul_mul, mat3QS3_mul_smul, mat3QS3_smul_smul]
  rw [hN]
  generalize wedge120MNum g * wedge120MNum g = N2
  generalize wedge120MNum g = N1
  cases N2; cases N1
  simp only [x, twoWallParam, halfAngleCos,
    Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.smul_def, Mat3.smul, Mat3.id,
    QSqrt3.add_def, QSqrt3.add, QSqrt3.sub_def, QSqrt3.sub, QSqrt3.mul_def, QSqrt3.mul,
    QSqrt3.zero_def, QSqrt3.one_def, QSqrt3.ofQ]
  congr 1 <;> (congr 1 <;> grind)

private theorem wedge120M_tr_pow {g : Q} (hg : 0 < g) (n : Nat) :
    (wedge120M g ^ n).tr = QSqrt3.ofQ (1 + evalQ (chebPoly n) (twoWallParam (1 / 2) g)) := by
  let M := wedge120M g
  let x := twoWallParam (1 / 2) g
  have hM3 : M ^ 3 = QSqrt3.ofQ (x + 1) • (M ^ 2) - QSqrt3.ofQ (x + 1) • M + Mat3.id :=
    wedge120M_cayley_hamilton hg
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [evalQ_chebPoly_zero]
      simp only [HPow.hPow, Mat3.pow, Mat3.id, Mat3.tr, QSqrt3.add_def, QSqrt3.add,
        OfNat.ofNat, QSqrt3.ofQ]
      congr 1 <;> grind
    | 1 =>
      have h1 : M ^ 1 = M := mat3QS3_id_mul M
      rw [h1, wedge120M_tr hg, evalQ_chebPoly_one]
    | 2 =>
      rw [wedge120M_sq_tr hg, evalQ_chebPoly_two]
    | m + 3 =>
      have hpow : M ^ (m + 3) = M ^ m * M ^ 3 := mat3QS3_pow_add M m 3
      have hstep : M ^ (m + 3) =
          QSqrt3.ofQ (x + 1) • (M ^ (m + 2)) - QSqrt3.ofQ (x + 1) • (M ^ (m + 1)) + M ^ m := by
        rw [hpow, hM3, mat3QS3_left_distrib, mat3QS3_mul_sub, mat3QS3_mul_smul,
          mat3QS3_mul_smul, mat3QS3_mul_id, ← mat3QS3_pow_add M m 2]
        rfl
      rw [hstep, mat3QS3_tr_add, mat3QS3_tr_sub, mat3QS3_tr_smul, mat3QS3_tr_smul]
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      rw [evalQ_chebPoly_succ_succ (m + 1) x, evalQ_chebPoly_succ_succ m x]
      rw [← QSqrt3.ofQ_mul, ← QSqrt3.ofQ_mul, ← QSqrt3.ofQ_sub, ← QSqrt3.ofQ_add]
      congr 1
      grind

/-- **Corollary 2(c) (Non-Vacuous `120°` Wedge in `GL(3, ℚ(√3))`):**
For the genuine `120°` wedge with unit normals `(1, 0)` and `(1/2, √3/2)` over `ℚ(√3)`,
NO rational mass parameter `γ > 0` yields a finite-order two-wall return map. -/
theorem wedge_120_no_rational_finite_order {g : Q} (hg : 0 < g) :
    ∀ k, 1 ≤ k → wedge120M g ^ k ≠ Mat3.id := by
  intro k hk hpow
  have htr : (wedge120M g ^ k).tr = QSqrt3.ofQ 3 := by
    rw [hpow]
    simp only [Mat3.id, Mat3.tr, QSqrt3.add_def, QSqrt3.add, OfNat.ofNat, QSqrt3.ofQ]
    congr 1 <;> grind
  rw [wedge120M_tr_pow hg k] at htr
  have htr_q : 1 + evalQ (chebPoly k) (twoWallParam (1 / 2) g) = 3 := QSqrt3.ofQ_inj.mp htr
  have hev : evalQ (chebPoly k) (twoWallParam (1 / 2) g) = 2 := by grind
  have h := (chebyshev_collapse_param (ca := 1 / 2) (by decide) (by decide) hg).mp ⟨k, hk, hev⟩
  rcases h with h1 | h2 | h3
  · rw [h1] at hg; exact absurd hg (by decide)
  · have h0 : g = 0 := by grind
    rw [h0] at hg; exact absurd hg (by decide)
  · have hneg : g = -(2 / 3) := by grind
    rw [hneg] at hg; exact absurd hg (by decide)

end Billiards.NoSlip
