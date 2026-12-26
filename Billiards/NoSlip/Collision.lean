/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Mat3

/-!
# Theorem 1: No-Slip Collision Matrix, Energy Invariance, Two-Wall Trace, and Cayley–Hamilton

Formalizes the physical 2D elastic no-slip collision operator
`R_phys c s g = (2 / (1 + g)) • outer (-s, c, 1) (-s, c, g) - I₃ ∈ GL(3, Q)`
and proves:
- `R_phys_sq`: `R_phys^2 = I₃`
- `R_phys_det`: `det(R_phys) = 1`
- `R_phys_tr`: `tr(R_phys) = -1`
- `R_phys_energy`: `Q_energy g (R_phys *ᵥ w) = Q_energy g w`
- `twoWall_det`: `det(M) = 1`
- `twoWall_tr`: `tr(M) = 1 + (4 σ² - 2)` where `σ = (c_α + g) / (1 + g)`
- `twoWall_cayley_hamilton`: `M³ - (x + 1) M² + (x + 1) M - I₃ = 0`
-/

namespace Billiards.NoSlip

/-- Rank-1 idempotent projection `P_γ(c, s) = (1 / (1 + γ)) · p qᵀ` with
`p = (-s, c, 1)` and `q = (-s, c, γ)`. -/
def P_proj (c s g : Q) : Mat3 Q :=
  (1 / (1 + g)) • Mat3.outer ⟨-s, c, 1⟩ ⟨-s, c, g⟩

/-- Physical no-slip collision matrix `R̃_γ(c, s) = 2 P_γ(c, s) - I₃ ∈ GL(3, Q)`. -/
def R_phys (c s g : Q) : Mat3 Q :=
  (2 : Q) • P_proj c s g - Mat3.id

/-- Kinetic energy quadratic form `Q_γ(v_x, v_y, u) = v_x² + v_y² + γ u²`. -/
def Q_energy (g : Q) (w : Vec3 Q) : Q :=
  w.x * w.x + w.y * w.y + g * w.z * w.z

/-- Two-wall return map `M = R̃_γ(c₂, s₂) R̃_γ(c₁, s₁)`. -/
def twoWall (c1 s1 c2 s2 g : Q) : Mat3 Q :=
  R_phys c2 s2 g * R_phys c1 s1 g

/-- Half-angle cosine `σ(α, γ) = (c_α + γ) / (1 + γ)`. -/
def halfAngleCos (c_alpha g : Q) : Q :=
  (c_alpha + g) / (1 + g)

/-- Trace parameter `x(α, γ) = 4 σ(α, γ)² - 2`. -/
def twoWallParam (c_alpha g : Q) : Q :=
  4 * halfAngleCos c_alpha g * halfAngleCos c_alpha g - 2

private theorem one_add_g_ne_zero {g : Q} (hg : 0 < g) : 1 + g ≠ 0 := by
  have h01 : (0 : Q) < 1 := by decide
  exact Q.ne_of_gt (Q.add_pos h01 hg)

private theorem P_proj_sq {c s g : Q} (hc : c * c + s * s = 1) (hg : 0 < g) :
    P_proj c s g * P_proj c s g = P_proj c s g := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero hg
  unfold P_proj
  rw [Mat3.smul_mul, Mat3.mul_smul, Mat3.outer_mul_outer, Mat3.smul_smul, Mat3.smul_smul]
  congr 1
  simp only [Vec3.dot]
  grind

private theorem P_proj_tr {c s g : Q} (hc : c * c + s * s = 1) (hg : 0 < g) :
    (P_proj c s g).tr = 1 := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero hg
  unfold P_proj
  rw [Mat3.tr_smul, Mat3.tr_outer]
  simp only [Vec3.dot]
  grind

private theorem P_proj_mul_P_proj_tr {c1 s1 c2 s2 g : Q} (hg : 0 < g) :
    (P_proj c2 s2 g * P_proj c1 s1 g).tr =
      halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero hg
  unfold P_proj halfAngleCos
  rw [Mat3.smul_mul, Mat3.mul_smul, Mat3.outer_mul_outer, Mat3.tr_smul, Mat3.tr_smul, Mat3.tr_smul,
    Mat3.tr_outer]
  simp only [Vec3.dot]
  grind

private theorem P_proj_mul_triple {c1 s1 c2 s2 g : Q} (hg : 0 < g) :
    P_proj c2 s2 g * P_proj c1 s1 g * P_proj c2 s2 g =
      (halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g) •
        P_proj c2 s2 g := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero hg
  unfold P_proj halfAngleCos
  simp only [Mat3.smul_mul, Mat3.mul_smul, Mat3.outer_mul_outer, Mat3.smul_smul]
  congr 1
  simp only [Vec3.dot]
  grind

private theorem P_proj_mul_triple' {c1 s1 c2 s2 g : Q} (hg : 0 < g) :
    P_proj c1 s1 g * P_proj c2 s2 g * P_proj c1 s1 g =
      (halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g) •
        P_proj c1 s1 g := by
  have h := P_proj_mul_triple (c1 := c2) (s1 := s2) (c2 := c1) (s2 := s1) hg
  have hcomm : c2 * c1 + s2 * s1 = c1 * c2 + s1 * s2 := by grind
  rw [hcomm] at h
  exact h

/-- **Theorem 1(a):** The physical no-slip collision matrix is an involution (`R̃_γ² = I₃`). -/
theorem R_phys_sq {c s g : Q} (hc : c * c + s * s = 1) (hg : 0 < g) :
    R_phys c s g * R_phys c s g = Mat3.id := by
  unfold R_phys
  have hP := P_proj_sq hc hg
  rw [Mat3.sub_mul, Mat3.mul_sub, Mat3.mul_sub, Mat3.id_mul, Mat3.mul_id, Mat3.id_mul]
  rw [Mat3.smul_mul, Mat3.mul_smul, Mat3.smul_smul, hP]
  generalize P_proj c s g = P
  cases P
  simp only [Mat3.smul_def, Mat3.smul, Mat3.sub_def, Mat3.sub, Mat3.id]
  congr 1 <;> grind

/-- **Theorem 1(b):** The physical no-slip collision matrix has determinant `1`. -/
theorem R_phys_det {c s g : Q} (hc : c * c + s * s = 1) (hg : 0 < g) :
    (R_phys c s g).det = 1 := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero hg
  unfold R_phys P_proj
  rw [Mat3.smul_smul, Mat3.det_outer_sub_id]
  simp only [Vec3.dot]
  grind

/-- **Theorem 1(c):** The physical no-slip collision matrix has trace `-1`. -/
theorem R_phys_tr {c s g : Q} (hc : c * c + s * s = 1) (hg : 0 < g) :
    (R_phys c s g).tr = -1 := by
  unfold R_phys
  rw [Mat3.tr_sub, Mat3.tr_smul, P_proj_tr hc hg, Mat3.tr_id]
  grind

/-- **Theorem 1(d):** The physical no-slip collision preserves kinetic energy `Q_γ`. -/
theorem R_phys_energy {c s g : Q} (hc : c * c + s * s = 1) (hg : 0 < g) (w : Vec3 Q) :
    Q_energy g ((R_phys c s g).mulVec w) = Q_energy g w := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero hg
  cases w with | mk wx wy wz =>
  simp only [R_phys, P_proj, Q_energy, Mat3.smul_def, Mat3.smul, Mat3.outer, Mat3.id,
    Mat3.sub_def, Mat3.sub, Mat3.mulVec]
  grind

/-- **Theorem 1(e):** Every two-wall return map has determinant `1`. -/
theorem twoWall_det {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) :
    (twoWall c1 s1 c2 s2 g).det = 1 := by
  unfold twoWall
  rw [Mat3.det_mul, R_phys_det hc2 hg, R_phys_det hc1 hg, Q.mul_one]

/-- **Theorem 1(f):** Exact two-wall trace formula `tr(M) = 1 + (4 σ² - 2)`. -/
theorem twoWall_tr {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) :
    (twoWall c1 s1 c2 s2 g).tr = 1 + twoWallParam (c1 * c2 + s1 * s2) g := by
  unfold twoWall R_phys twoWallParam
  rw [Mat3.sub_mul, Mat3.mul_sub, Mat3.mul_sub, Mat3.id_mul, Mat3.mul_id, Mat3.id_mul]
  rw [Mat3.smul_mul, Mat3.mul_smul, Mat3.smul_smul]
  rw [Mat3.tr_sub, Mat3.tr_sub, Mat3.tr_sub, Mat3.tr_smul, Mat3.tr_smul, Mat3.tr_smul]
  rw [P_proj_tr hc1 hg, P_proj_tr hc2 hg, P_proj_mul_P_proj_tr hg, Mat3.tr_id]
  grind

/-- Helper: expands `twoWall` in terms of the two rank-1 projections `P₁, P₂`. -/
private theorem twoWall_eq_proj (c1 s1 c2 s2 g : Q) :
    twoWall c1 s1 c2 s2 g =
      (4 : Q) • (P_proj c2 s2 g * P_proj c1 s1 g) - (2 : Q) • P_proj c2 s2 g -
      (2 : Q) • P_proj c1 s1 g + Mat3.id := by
  unfold twoWall R_phys
  rw [Mat3.sub_mul, Mat3.mul_sub, Mat3.mul_sub, Mat3.id_mul, Mat3.mul_id, Mat3.id_mul]
  rw [Mat3.smul_mul, Mat3.mul_smul, Mat3.smul_smul]
  generalize P_proj c2 s2 g = P2
  generalize P_proj c1 s1 g = P1
  cases P2; cases P1
  simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub,
    Mat3.mul_def, Mat3.mul, Mat3.id]
  congr 1 <;> grind

/-- Helper: expands `M²` in terms of `I, P₁, P₂, P₂P₁, P₁P₂`. -/
private theorem twoWall_sq_eq_proj {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) :
    let M := twoWall c1 s1 c2 s2 g
    let σ := halfAngleCos (c1 * c2 + s1 * s2) g
    let P1 := P_proj c1 s1 g
    let P2 := P_proj c2 s2 g
    M ^ 2 = Mat3.id - (8 * σ * σ) • P1 - (8 * σ * σ) • P2 +
      (16 * σ * σ - 4) • (P2 * P1) + (4 : Q) • (P1 * P2) := by
  intro M σ P1 P2
  have hP1 : P1 * P1 = P1 := P_proj_sq hc1 hg
  have hP2 : P2 * P2 = P2 := P_proj_sq hc2 hg
  have hP212 : P2 * P1 * P2 = (σ * σ) • P2 := P_proj_mul_triple hg
  have hP121 : P1 * P2 * P1 = (σ * σ) • P1 := P_proj_mul_triple' hg
  have hM : M = (4 : Q) • (P2 * P1) - (2 : Q) • P2 - (2 : Q) • P1 + Mat3.id :=
    twoWall_eq_proj c1 s1 c2 s2 g
  have hMP1 : M * P1 = (2 : Q) • (P2 * P1) - P1 := by
    rw [hM, Mat3.right_distrib, Mat3.sub_mul, Mat3.sub_mul, Mat3.id_mul, Mat3.smul_mul,
      Mat3.smul_mul, Mat3.smul_mul, Mat3.mul_assoc, hP1]
    generalize P2 * P1 = A; cases A; cases P1
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub]
    congr 1 <;> grind
  have hMP2 : M * P2 = (4 * σ * σ - 1) • P2 - (2 : Q) • (P1 * P2) := by
    rw [hM, Mat3.right_distrib, Mat3.sub_mul, Mat3.sub_mul, Mat3.id_mul, Mat3.smul_mul,
      Mat3.smul_mul, Mat3.smul_mul, hP2, hP212, Mat3.smul_smul]
    generalize P1 * P2 = B; cases B; cases P2
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub]
    congr 1 <;> grind
  have hMP21 : M * (P2 * P1) = (4 * σ * σ - 1) • (P2 * P1) - (2 * σ * σ) • P1 := by
    rw [← Mat3.mul_assoc, hMP2, Mat3.sub_mul, Mat3.smul_mul, Mat3.smul_mul, hP121, Mat3.smul_smul]
    generalize P2 * P1 = A; cases A; cases P1
    simp only [Mat3.smul_def, Mat3.smul, Mat3.sub_def, Mat3.sub]
    congr 1 <;> grind
  calc M ^ 2
      = M * M := Mat3.pow_two M
    _ = M * ((4 : Q) • (P2 * P1) - (2 : Q) • P2 - (2 : Q) • P1 + Mat3.id) := by rw [← hM]
    _ = (4 : Q) • (M * (P2 * P1)) - (2 : Q) • (M * P2) - (2 : Q) • (M * P1) + M := by
        simp only [Mat3.left_distrib, Mat3.mul_sub, Mat3.mul_id, Mat3.mul_smul]
    _ = (4 : Q) • ((4 * σ * σ - 1) • (P2 * P1) - (2 * σ * σ) • P1) -
        (2 : Q) • ((4 * σ * σ - 1) • P2 - (2 : Q) • (P1 * P2)) -
        (2 : Q) • ((2 : Q) • (P2 * P1) - P1) +
        ((4 : Q) • (P2 * P1) - (2 : Q) • P2 - (2 : Q) • P1 + Mat3.id) := by
        rw [hMP21, hMP2, hMP1, hM]
    _ = Mat3.id - (8 * σ * σ) • P1 - (8 * σ * σ) • P2 +
        (16 * σ * σ - 4) • (P2 * P1) + (4 : Q) • (P1 * P2) := by
        generalize P2 * P1 = A; generalize P1 * P2 = B
        cases A; cases B; cases P1; cases P2
        simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.id]
        congr 1 <;> grind

/-- **Theorem 1(g):** Exact Cayley–Hamilton identity
`M³ - (x + 1) M² + (x + 1) M - I₃ = 0` for any two-wall return map `M`. -/
theorem twoWall_cayley_hamilton {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) :
    let M := twoWall c1 s1 c2 s2 g
    let x := twoWallParam (c1 * c2 + s1 * s2) g
    M ^ 3 - (x + 1) • (M ^ 2) + (x + 1) • M - Mat3.id = Mat3.zero := by
  intro M x
  let σ := halfAngleCos (c1 * c2 + s1 * s2) g
  let P1 := P_proj c1 s1 g
  let P2 := P_proj c2 s2 g
  have hx : x = 4 * σ * σ - 2 := rfl
  have hP1 : P1 * P1 = P1 := P_proj_sq hc1 hg
  have hP2 : P2 * P2 = P2 := P_proj_sq hc2 hg
  have hP212 : P2 * P1 * P2 = (σ * σ) • P2 := P_proj_mul_triple hg
  have hP121 : P1 * P2 * P1 = (σ * σ) • P1 := P_proj_mul_triple' hg
  have hM : M = (4 : Q) • (P2 * P1) - (2 : Q) • P2 - (2 : Q) • P1 + Mat3.id :=
    twoWall_eq_proj c1 s1 c2 s2 g
  have hM2 : M ^ 2 = Mat3.id - (8 * σ * σ) • P1 - (8 * σ * σ) • P2 +
      (16 * σ * σ - 4) • (P2 * P1) + (4 : Q) • (P1 * P2) :=
    twoWall_sq_eq_proj hc1 hc2 hg
  let K : Mat3 Q := M ^ 2 - x • M + Mat3.id
  have hK : K = (4 - 4 * σ * σ) • (Mat3.id : Mat3 Q) - (4 : Q) • P1 - (4 : Q) • P2 +
      (4 : Q) • (P2 * P1) + (4 : Q) • (P1 * P2) := by
    change M ^ 2 - x • M + Mat3.id = _
    rw [hM2, hM, hx]
    generalize P2 * P1 = A; generalize P1 * P2 = B
    cases A; cases B; cases P1; cases P2
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.id]
    congr 1 <;> grind
  have hKP1 : K * P1 = Mat3.zero := by
    rw [hK]
    simp only [Mat3.right_distrib, Mat3.sub_mul, Mat3.smul_mul, Mat3.id_mul]
    rw [hP1, Mat3.mul_assoc P2 P1 P1, hP1, hP121, Mat3.smul_smul]
    generalize P2 * P1 = A
    cases A; cases P1
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.zero]
    congr 1 <;> grind
  have hKP2 : K * P2 = Mat3.zero := by
    rw [hK]
    simp only [Mat3.right_distrib, Mat3.sub_mul, Mat3.smul_mul, Mat3.id_mul]
    rw [hP2, Mat3.mul_assoc P1 P2 P2, hP2, hP212, Mat3.smul_smul]
    generalize P1 * P2 = B
    cases B; cases P2
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.zero]
    congr 1 <;> grind
  have hKM : K * (M - Mat3.id) = Mat3.zero := by
    have hMsub : M - Mat3.id =
        (4 : Q) • (P2 * P1) - (2 : Q) • P2 - (2 : Q) • P1 := by
      rw [hM, Mat3.add_sub_cancel]
    rw [hMsub, Mat3.mul_sub, Mat3.mul_sub, Mat3.mul_smul, Mat3.mul_smul, Mat3.mul_smul]
    rw [← Mat3.mul_assoc, hKP2, Mat3.zero_mul, hKP1, Mat3.smul_zero, Mat3.smul_zero,
      Mat3.sub_self, Mat3.sub_self]
  have hfactor : K * (M - Mat3.id) = M ^ 3 - (x + 1) • (M ^ 2) + (x + 1) • M - Mat3.id := by
    change (M ^ 2 - x • M + Mat3.id) * (M - Mat3.id) = _
    rw [Mat3.mul_sub, Mat3.mul_id, Mat3.right_distrib, Mat3.sub_mul, Mat3.smul_mul, Mat3.id_mul]
    rw [← Mat3.pow_succ M 2, ← Mat3.pow_two M]
    generalize M ^ 3 = M3; generalize M ^ 2 = M2
    cases M3; cases M2; cases M
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.id]
    congr 1 <;> grind
  rw [← hfactor, hKM]

/-- Trace of `M²` equals `1 + (x² - 2)`. -/
theorem twoWall_sq_tr {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) :
    let M := twoWall c1 s1 c2 s2 g
    let x := twoWallParam (c1 * c2 + s1 * s2) g
    (M ^ 2).tr = 1 + (x * x - 2) := by
  intro M x
  have hM2 := twoWall_sq_eq_proj hc1 hc2 hg
  dsimp only at hM2
  rw [hM2, Mat3.tr_add, Mat3.tr_add, Mat3.tr_sub, Mat3.tr_sub, Mat3.tr_id,
    Mat3.tr_smul, Mat3.tr_smul, Mat3.tr_smul, Mat3.tr_smul,
    P_proj_tr hc1 hg, P_proj_tr hc2 hg, Mat3.tr_mul_comm (P_proj c1 s1 g) (P_proj c2 s2 g),
    P_proj_mul_P_proj_tr hg]
  dsimp only [x, twoWallParam]
  grind

/-- When `σ = 0`, `M² = I₃`. -/
theorem twoWall_sq_eq_id_of_sigma_zero {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) (hσ : halfAngleCos (c1 * c2 + s1 * s2) g = 0) :
    twoWall c1 s1 c2 s2 g ^ 2 = Mat3.id := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero hg
  have hca : c1 * c2 + s1 * s2 + g = 0 := by
    unfold halfAngleCos at hσ
    have hmul := congrArg (fun z => z * (1 + g)) hσ
    dsimp at hmul
    rw [Q.div_mul_cancel h1g, Q.zero_mul] at hmul
    exact hmul
  have hP21 : P_proj c2 s2 g * P_proj c1 s1 g = Mat3.zero := by
    unfold P_proj
    rw [Mat3.smul_mul, Mat3.mul_smul, Mat3.outer_mul_outer]
    have hdot : Vec3.dot ⟨-s2, c2, g⟩ ⟨-s1, c1, 1⟩ = 0 := by
      simp only [Vec3.dot]; grind
    rw [hdot, Mat3.zero_smul, Mat3.smul_zero, Mat3.smul_zero]
  have hP12 : P_proj c1 s1 g * P_proj c2 s2 g = Mat3.zero := by
    unfold P_proj
    rw [Mat3.smul_mul, Mat3.mul_smul, Mat3.outer_mul_outer]
    have hdot : Vec3.dot ⟨-s1, c1, g⟩ ⟨-s2, c2, 1⟩ = 0 := by
      simp only [Vec3.dot]; grind
    rw [hdot, Mat3.zero_smul, Mat3.smul_zero, Mat3.smul_zero]
  have hM : twoWall c1 s1 c2 s2 g = Mat3.id - (2 : Q) • P_proj c2 s2 g - (2 : Q) • P_proj c1 s1 g := by
    rw [twoWall_eq_proj, hP21, Mat3.smul_zero]
    generalize P_proj c2 s2 g = P2; generalize P_proj c1 s1 g = P1
    cases P2; cases P1
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub,
      Mat3.zero, Mat3.id]
    congr 1 <;> grind
  rw [Mat3.pow_two, hM]
  have hP1 := P_proj_sq hc1 hg
  have hP2 := P_proj_sq hc2 hg
  simp only [Mat3.sub_mul, Mat3.mul_sub, Mat3.id_mul, Mat3.mul_id, Mat3.smul_mul, Mat3.mul_smul,
    hP1, hP2, hP12, hP21, Mat3.smul_zero]
  generalize P_proj c2 s2 g = P2; generalize P_proj c1 s1 g = P1
  cases P2; cases P1
  simp only [Mat3.smul_def, Mat3.smul, Mat3.sub_def, Mat3.sub, Mat3.zero, Mat3.id]
  congr 1 <;> grind

/-- When `x = -1`, `M³ = I₃`. -/
theorem twoWall_cube_eq_id_of_x_neg_one {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) (hx : twoWallParam (c1 * c2 + s1 * s2) g = -1) :
    twoWall c1 s1 c2 s2 g ^ 3 = Mat3.id := by
  have hch := twoWall_cayley_hamilton hc1 hc2 hg
  dsimp only at hch
  rw [hx] at hch
  have h0 : (-1 : Q) + 1 = 0 := by grind
  rw [h0, Mat3.zero_smul, Mat3.zero_smul] at hch
  rw [← Mat3.sub_eq_zero]
  have heq : twoWall c1 s1 c2 s2 g ^ 3 - Mat3.zero + Mat3.zero - Mat3.id =
      twoWall c1 s1 c2 s2 g ^ 3 - Mat3.id := by
    generalize twoWall c1 s1 c2 s2 g ^ 3 = A
    cases A
    simp only [Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub, Mat3.zero, Mat3.id]
    congr 1 <;> grind
  rw [← heq]
  exact hch

end Billiards.NoSlip
