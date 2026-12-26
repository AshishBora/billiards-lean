/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.ChebyshevNiven

/-!
# Theorem 3: Universal `γ`-Independent Strip Conservation Law & Rational Periodicity Dichotomy

Formalizes the exact 2-bounce parallel-strip map `stripStep` / `stripIter` and proves:
- `stripInvariant_conserved`: `J(st') = J(st)` where `J = x + (W / (2 vy)) (vx + u)`,
  universally for all `γ > 0` (independent of `γ`).
- `strip_energy_conserved`: `vx_n² + γ u_n² = vx_0² + γ u_0²` for all `n ≥ 0`.
- `strip_boundedness`: `(x_n - x_0)² ≤ (W² / vy²) ((1 + γ) / γ) (vx_0² + γ u_0²)` for all `n ≥ 0`.
- `strip_rational_periodicity_iff`: uniform spatial periodicity holds iff `γ ∈ {1/3, 1, 3}`
  (period 2 cycles = 4 bounces at `γ = 1`; period 3 cycles = 6 bounces at `γ ∈ {1/3, 3}`),
  and for `γ ∉ {1/3, 1, 3}`, NO orbit with `(vx_0, u_0) ≠ (0, 0)` is ever periodic.
-/

namespace Billiards.NoSlip

/-- State of a disk immediately after a bottom-wall (`y = 0`) collision in a strip of width `W`. -/
structure StripState where
  x : Q
  vx : Q
  vy : Q
  u : Q
  deriving DecidableEq

/-- Exact 2-bounce parallel-strip map: bottom `(0,1)` → top `(0,-1)` → bottom `(0,1)`. -/
def stripStep (W g : Q) (st : StripState) : StripState :=
  let w0 : Vec3 Q := ⟨st.vx, st.vy, st.u⟩
  let w1 : Vec3 Q := (R_phys 0 (-1) g).mulVec w0
  let w2 : Vec3 Q := (R_phys 0 1 g).mulVec w1
  let x' : Q := st.x + (W / st.vy) * (st.vx + w1.x)
  ⟨x', w2.x, w2.y, w2.z⟩

/-- `n`-fold iteration of the 2-bounce strip map (`2n` collisions). -/
def stripIter (W g : Q) : Nat → StripState → StripState
  | 0, st => st
  | n + 1, st => stripStep W g (stripIter W g n st)

/-- Universal `γ`-independent conserved quantity `J(x, vx, vy, u) = x + (W / (2 vy)) (vx + u)`. -/
def stripInvariant (W : Q) (st : StripState) : Q :=
  st.x + (W / (2 * st.vy)) * (st.vx + st.u)

/-- The two-wall velocity matrix for the parallel strip (`top` then `bottom`). -/
def stripMat (g : Q) : Mat3 Q :=
  twoWall 0 (-1) 0 1 g

private theorem one_add_g_ne_zero' {g : Q} (hg : 0 < g) : 1 + g ≠ 0 :=
  Q.ne_of_gt (Q.add_pos (by decide) hg)

private theorem stripStep_vy (W g : Q) (st : StripState) (hg : 0 < g) :
    (stripStep W g st).vy = st.vy := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero' hg
  cases st
  simp only [stripStep, R_phys, P_proj, Mat3.smul_def, Mat3.smul, Mat3.outer,
    Mat3.sub_def, Mat3.sub, Mat3.id, Mat3.mulVec]
  grind

private theorem stripStep_vel (W g : Q) (st : StripState) :
    let st' := stripStep W g st
    (⟨st'.vx, st'.vy, st'.u⟩ : Vec3 Q) = (stripMat g).mulVec ⟨st.vx, st.vy, st.u⟩ := by
  cases st
  simp only [stripStep, stripMat, twoWall, Mat3.mul_def, Mat3.mul, Mat3.mulVec]
  generalize R_phys 0 1 g = A
  generalize R_phys 0 (-1) g = B
  cases A; cases B
  congr 1 <;> grind

private theorem stripIter_vy (W g : Q) (st : StripState) (hg : 0 < g) (n : Nat) :
    (stripIter W g n st).vy = st.vy := by
  induction n with
  | zero => rfl
  | succ k ih => rw [stripIter, stripStep_vy W g _ hg, ih]

private theorem mat3_mul_pow_comm (A : Mat3 Q) (k : Nat) : A * A ^ k = A ^ k * A := by
  induction k with
  | zero => rw [Mat3.pow_zero, Mat3.mul_id, Mat3.id_mul]
  | succ m ih => rw [Mat3.pow_succ, ← Mat3.mul_assoc, ih, Mat3.mul_assoc]

private theorem mat3_mulVec_mul (A B : Mat3 Q) (v : Vec3 Q) :
    A.mulVec (B.mulVec v) = (A * B).mulVec v := by
  cases A; cases B; cases v
  simp only [Mat3.mul_def, Mat3.mul, Mat3.mulVec]
  congr 1 <;> grind

private theorem stripIter_vel (W g : Q) (st : StripState) (n : Nat) :
    let stn := stripIter W g n st
    (⟨stn.vx, stn.vy, stn.u⟩ : Vec3 Q) = (stripMat g ^ n).mulVec ⟨st.vx, st.vy, st.u⟩ := by
  induction n with
  | zero =>
    simp only [stripIter, Mat3.pow_zero, Mat3.id, Mat3.mulVec]
    cases st; congr 1 <;> grind
  | succ k ih =>
    simp only [stripIter, Mat3.pow_succ]
    rw [stripStep_vel, ih, mat3_mulVec_mul, mat3_mul_pow_comm]

/-- **Theorem 3(a) (Universal `γ`-Independent Conservation Law):**
For every `γ > 0` and every `st` with `vy ≠ 0`, `J(stripStep W g st) = J(st)`. -/
theorem stripInvariant_conserved (W g : Q) (st : StripState) (hvy : st.vy ≠ 0) (hg : 0 < g) :
    stripInvariant W (stripStep W g st) = stripInvariant W st := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero' hg
  cases st
  simp only [stripInvariant, stripStep, R_phys, P_proj, Mat3.smul_def, Mat3.smul, Mat3.outer,
    Mat3.sub_def, Mat3.sub, Mat3.id, Mat3.mulVec] at hvy ⊢
  grind

/-- Iterated conservation of `stripInvariant`. -/
theorem stripInvariant_iter (W g : Q) (st : StripState) (hvy : st.vy ≠ 0) (hg : 0 < g) (n : Nat) :
    stripInvariant W (stripIter W g n st) = stripInvariant W st := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hvyk : (stripIter W g k st).vy ≠ 0 := by
      rw [stripIter_vy W g st hg k]; exact hvy
    rw [stripIter, stripInvariant_conserved W g _ hvyk hg, ih]

/-- **Theorem 3(b) (Transverse-Rotational Energy Conservation):**
For all `n ≥ 0` and `γ > 0`, `vx_n² + γ u_n² = vx_0² + γ u_0²`. -/
theorem strip_energy_conserved (W g : Q) (st : StripState) (hg : 0 < g) (n : Nat) :
    let stn := stripIter W g n st
    stn.vx * stn.vx + g * stn.u * stn.u = st.vx * st.vx + g * st.u * st.u := by
  have hstep : ∀ s : StripState,
      let s' := stripStep W g s
      s'.vx * s'.vx + g * s'.u * s'.u = s.vx * s.vx + g * s.u * s.u := by
    intro s
    have h1g : 1 + g ≠ 0 := one_add_g_ne_zero' hg
    cases s
    simp only [stripStep, R_phys, P_proj, Mat3.smul_def, Mat3.smul, Mat3.outer,
      Mat3.sub_def, Mat3.sub, Mat3.id, Mat3.mulVec]
    grind
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [stripIter, hstep, ih]

/-- **Theorem 3(c) (Exact Rational Strip Boundedness):**
For all `n ≥ 0`, `γ > 0`, and `vy ≠ 0`,
`(x_n - x_0)² ≤ (W² / vy²) · ((1 + γ) / γ) · (vx_0² + γ u_0²)`. -/
theorem strip_boundedness (W g : Q) (st : StripState) (hvy : st.vy ≠ 0) (hg : 0 < g) (n : Nat) :
    let stn := stripIter W g n st
    (stn.x - st.x) * (stn.x - st.x) ≤
      (W * W / (st.vy * st.vy)) * ((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u) := by
  intro stn
  have hinv := stripInvariant_iter W g st hvy hg n
  have hvy_n : stn.vy = st.vy := stripIter_vy W g st hg n
  have hE := strip_energy_conserved W g st hg n
  dsimp only [stripInvariant] at hinv
  rw [hvy_n] at hinv
  have hdx : stn.x - st.x = (W / (2 * st.vy)) * ((st.vx + st.u) - (stn.vx + stn.u)) := by
    grind
  -- Cauchy-Schwarz bound: (vx + u)^2 ≤ ((1 + g) / g) * (vx^2 + g * u^2)
  have hcs : ∀ vx u : Q, (vx + u) * (vx + u) ≤ ((1 + g) / g) * (vx * vx + g * u * u) := by
    intro vx u
    rw [← Q.sub_nonneg]
    have hg_ne : g ≠ 0 := Q.ne_of_gt hg
    have hid : ((1 + g) / g) * (vx * vx + g * u * u) - (vx + u) * (vx + u) =
        ((vx - g * u) * (vx - g * u)) * g⁻¹ := by
      grind
    rw [hid]
    exact Q.mul_nonneg (Q.sq_nonneg _) (Q.le_of_lt (Q.inv_pos_of_pos hg))
  have hcs0 := hcs st.vx st.u
  have hcsn := hcs stn.vx stn.u
  rw [hE] at hcsn
  -- (a - b)^2 ≤ 2 * (a^2 + b^2)
  have hdiff_sq :
      ((st.vx + st.u) - (stn.vx + stn.u)) * ((st.vx + st.u) - (stn.vx + stn.u)) ≤
        4 * (((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u)) := by
    have h2ab : ((st.vx + st.u) - (stn.vx + stn.u)) * ((st.vx + st.u) - (stn.vx + stn.u)) ≤
        2 * ((st.vx + st.u) * (st.vx + st.u) + (stn.vx + stn.u) * (stn.vx + stn.u)) := by
      rw [← Q.sub_nonneg]
      have hid : 2 * ((st.vx + st.u) * (st.vx + st.u) + (stn.vx + stn.u) * (stn.vx + stn.u)) -
          ((st.vx + st.u) - (stn.vx + stn.u)) * ((st.vx + st.u) - (stn.vx + stn.u)) =
          ((st.vx + st.u) + (stn.vx + stn.u)) * ((st.vx + st.u) + (stn.vx + stn.u)) := by grind
      rw [hid]
      exact Q.sq_nonneg _
    have hsum : (st.vx + st.u) * (st.vx + st.u) + (stn.vx + stn.u) * (stn.vx + stn.u) ≤
        2 * (((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u)) := by
      have h1 := Q.add_le_add_right hcs0 ((stn.vx + stn.u) * (stn.vx + stn.u))
      have h2 := Q.add_le_add_right hcsn (((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u))
      rw [Q.add_comm ((stn.vx + stn.u) * (stn.vx + stn.u))] at h2
      have h3 := Q.le_trans h1 h2
      have heq : ((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u) +
          ((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u) =
          2 * (((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u)) := by grind
      rw [heq] at h3
      exact h3
    have h2sum := Q.mul_le_mul_of_nonneg_left hsum (by decide : (0 : Q) ≤ 2)
    have h4eq : 2 * (2 * (((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u))) =
        4 * (((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u)) := by grind
    rw [h4eq] at h2sum
    exact Q.le_trans h2ab h2sum
  have hcoef_nn : 0 ≤ (W / (2 * st.vy)) * (W / (2 * st.vy)) := Q.sq_nonneg _
  have hmul := Q.mul_le_mul_of_nonneg_left hdiff_sq hcoef_nn
  have hlhs : (stn.x - st.x) * (stn.x - st.x) =
      (W / (2 * st.vy)) * (W / (2 * st.vy)) *
        (((st.vx + st.u) - (stn.vx + stn.u)) * ((st.vx + st.u) - (stn.vx + stn.u))) := by
    rw [hdx]; grind
  have hrhs : (W / (2 * st.vy)) * (W / (2 * st.vy)) *
      (4 * (((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u))) =
      (W * W / (st.vy * st.vy)) * ((1 + g) / g) * (st.vx * st.vx + g * st.u * st.u) := by
    have hg_ne : g ≠ 0 := Q.ne_of_gt hg
    clear hcs hcs0 hcsn hdiff_sq hmul hinv hE hdx hlhs
    grind
  rw [hlhs, ← hrhs]
  exact hmul

/-- Block-diagonal structure of `stripMat g`: fixes the `y`-component and decouples `(x, z)`. -/
private theorem stripMat_block (g : Q) (hg : 0 < g) :
    let M := stripMat g
    M.m01 = 0 ∧ M.m10 = 0 ∧ M.m11 = 1 ∧ M.m12 = 0 ∧ M.m21 = 0 := by
  have h1g : 1 + g ≠ 0 := one_add_g_ne_zero' hg
  simp only [stripMat, twoWall, R_phys, P_proj, Mat3.smul_def, Mat3.smul, Mat3.outer,
    Mat3.sub_def, Mat3.sub, Mat3.id, Mat3.mul_def, Mat3.mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem stripMat_pow_block (g : Q) (hg : 0 < g) (k : Nat) :
    let N := stripMat g ^ k
    N.m01 = 0 ∧ N.m10 = 0 ∧ N.m11 = 1 ∧ N.m12 = 0 ∧ N.m21 = 0 := by
  have hM := stripMat_block g hg
  induction k with
  | zero => simp [Mat3.pow_zero, Mat3.id]
  | succ m ih =>
    rcases hM with ⟨h01, h10, h11, h12, h21⟩
    rcases ih with ⟨i01, i10, i11, i12, i21⟩
    simp only [Mat3.pow_succ, Mat3.mul_def, Mat3.mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem stripMat_pow_det (g : Q) (hg : 0 < g) (k : Nat) :
    (stripMat g ^ k).det = 1 := by
  have h1 : (stripMat g).det = 1 :=
    twoWall_det (c1 := 0) (s1 := -1) (c2 := 0) (s2 := 1) (by decide) (by decide) hg
  induction k with
  | zero => exact Mat3.det_id
  | succ m ih => rw [Mat3.pow_succ, Mat3.det_mul, ih, h1, Q.mul_one]

/-- If `stripMat g ^ k` (`k ≥ 1`) fixes ANY nonzero transverse-rotational velocity `(vx, u)`,
then `γ ∈ {1/3, 1, 3}`. -/
theorem strip_nonzero_periodic_forces_gamma {W g : Q} (hg : 0 < g) {k : Nat} (hk : 1 ≤ k)
    {st : StripState} (hnz : st.vx ≠ 0 ∨ st.u ≠ 0)
    (hper : stripIter W g k st = st) :
    g = 1 / 3 ∨ g = 1 ∨ g = 3 := by
  have hvel := stripIter_vel W g st k
  dsimp only at hvel
  rw [hper] at hvel
  have hblk := stripMat_pow_block g hg k
  have hdet := stripMat_pow_det g hg k
  let N := stripMat g ^ k
  rcases hblk with ⟨h01, h10, h11, h12, h21⟩
  have hx_eq : N.m00 * st.vx + N.m02 * st.u = st.vx := by
    have h1 := congrArg Vec3.x hvel
    simp only [Mat3.mulVec] at h1
    grind
  have hz_eq : N.m20 * st.vx + N.m22 * st.u = st.u := by
    have h1 := congrArg Vec3.z hvel
    simp only [Mat3.mulVec] at h1
    grind
  have hdet2 : N.m00 * N.m22 - N.m02 * N.m20 = 1 := by
    simp only [Mat3.det] at hdet
    grind
  -- (N.m00 - 1) * vx + N.m02 * u = 0 and N.m20 * vx + (N.m22 - 1) * u = 0
  -- with (vx, u) ≠ (0, 0) forces det(A - I) = 0, hence tr(A) = 2 and tr(N) = 3!
  have hdet_sub : (N.m00 - 1) * (N.m22 - 1) - N.m02 * N.m20 = 0 := by
    rcases hnz with hvx | hu
    · have h0 : ((N.m00 - 1) * (N.m22 - 1) - N.m02 * N.m20) * st.vx = 0 := by grind
      rcases Q.mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h hvx
    · have h0 : ((N.m00 - 1) * (N.m22 - 1) - N.m02 * N.m20) * st.u = 0 := by grind
      rcases Q.mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h hu
  have htr : N.tr = 3 := by
    simp only [Mat3.tr]; grind
  -- Now tr(stripMat g ^ k) = 3 = 1 + C_k(x), so C_k(x) - 2 = 0 → rational_root_monic!
  have htr_cheb : N.tr = 1 + evalQ (chebPoly k) (twoWallParam (0 * 0 + (-1) * 1) g) :=
    twoWall_tr_pow (c1 := 0) (s1 := -1) (c2 := 0) (s2 := 1) (by decide) (by decide) hg k
  let x := twoWallParam (0 * 0 + (-1) * 1) g
  have hroot : evalQ (subConst (chebPoly k) 2) x = 0 := by
    rw [evalQ_subConst]
    change evalQ (chebPoly k) x - 2 = 0
    rw [htr] at htr_cheb
    grind
  obtain ⟨z, hz⟩ := rational_root_monic (isMonic_subConst (chebPoly_monic k hk) 2) hroot
  -- Bounds -2 ≤ x < 2
  have h1g_pos : 0 < 1 + g := Q.add_pos (by decide) hg
  have hσ_lo : -1 < halfAngleCos (-1) g := by
    unfold halfAngleCos
    have hnum : -(1 + g) < -1 + g := by
      have hpos : (0 : Q) < 2 * g := Q.mul_pos (by decide) hg
      rw [← Q.sub_pos]
      have heq : (-1 + g) - -(1 + g) = 2 * g := by grind
      rw [heq]; exact hpos
    have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
    have hl : -(1 + g) / (1 + g) = -1 := by
      have h1g_ne := Q.ne_of_gt h1g_pos; grind
    rw [hl] at hdiv; exact hdiv
  have hσ_hi : halfAngleCos (-1) g < 1 := by
    unfold halfAngleCos
    have hnum : -1 + g < 1 + g := Q.add_lt_add_right (by decide) g
    have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
    rw [Q.div_self (Q.ne_of_gt h1g_pos)] at hdiv; exact hdiv
  have hσ_sq_lt : halfAngleCos (-1) g * halfAngleCos (-1) g < 1 := by
    have h1 : 0 < 1 - halfAngleCos (-1) g := Q.sub_pos.mpr hσ_hi
    have h2 : 0 < 1 + halfAngleCos (-1) g := by
      have h := Q.sub_pos.mpr hσ_lo
      have heq : 1 + halfAngleCos (-1) g = halfAngleCos (-1) g - (-1) := by grind
      rw [heq]; exact h
    have h3 := Q.mul_pos h1 h2
    have heq : (1 - halfAngleCos (-1) g) * (1 + halfAngleCos (-1) g) =
        1 - halfAngleCos (-1) g * halfAngleCos (-1) g := by grind
    rw [heq] at h3; exact Q.sub_pos.mp h3
  have hca_eq : (0 : Q) * 0 + (-1 : Q) * 1 = -1 := by decide
  have hx_eq : x = 4 * halfAngleCos (-1) g * halfAngleCos (-1) g - 2 := by
    dsimp only [x, twoWallParam]; rw [hca_eq]
  have hx_ge : (-2 : Q) ≤ x := by
    rw [← Q.sub_nonneg, hx_eq]
    have heq : (4 * halfAngleCos (-1) g * halfAngleCos (-1) g - 2) - (-2) =
        4 * (halfAngleCos (-1) g * halfAngleCos (-1) g) := by grind
    rw [heq]; exact Q.mul_nonneg (by decide) (Q.sq_nonneg _)
  have hx_lt : x < 2 := by
    rw [← Q.sub_pos, hx_eq]
    have heq : 2 - (4 * halfAngleCos (-1) g * halfAngleCos (-1) g - 2) =
        4 * (1 - halfAngleCos (-1) g * halfAngleCos (-1) g) := by grind
    rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr hσ_sq_lt)
  rw [hz] at hx_ge hx_lt
  have hz_ge : (-2 : Int) ≤ z := by
    rw [Q.le_def] at hx_ge; change (-2 : Int) * 1 ≤ z * 1 at hx_ge; omega
  have hz_lt : z < 2 := by
    rw [Q.lt_def] at hx_lt; change z * 1 < 2 * 1 at hx_lt; omega
  have h1g_ne : 1 + g ≠ 0 := Q.ne_of_gt h1g_pos
  have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- x = -2 → σ = 0 → g = 1
    right; left
    have hsq0 : halfAngleCos (-1) g * halfAngleCos (-1) g = 0 := by
      rw [hx_eq] at hz; change _ = (-2 : Q) at hz; grind
    have hσ0 : halfAngleCos (-1) g = 0 := by
      rcases Q.mul_eq_zero.mp hsq0 with h | h <;> exact h
    unfold halfAngleCos at hσ0; grind
  · -- x = -1 → 4σ² = 1 → g = 1/3 ∨ g = 3
    have hfac : (2 * halfAngleCos (-1) g - 1) * (2 * halfAngleCos (-1) g + 1) = 0 := by
      rw [hx_eq] at hz; change _ = (-1 : Q) at hz; grind
    rcases Q.mul_eq_zero.mp hfac with hm | hp
    · right; right; unfold halfAngleCos at hm; grind
    · left; unfold halfAngleCos at hp; grind
  · exfalso
    have hsq2 : (2 * halfAngleCos (-1) g) * (2 * halfAngleCos (-1) g) = 2 := by
      rw [hx_eq] at hz; change _ = (0 : Q) at hz; grind
    exact Q.sq_ne_two _ hsq2
  · exfalso
    have hsq3 : (2 * halfAngleCos (-1) g) * (2 * halfAngleCos (-1) g) = 3 := by
      rw [hx_eq] at hz; change _ = (1 : Q) at hz; grind
    exact Q.sq_ne_three _ hsq3

/-- Helper: whenever `stripMat g ^ k = I₃`, `stripIter W g k st = st` automatically via
the universal conservation law `stripInvariant_iter`! -/
private theorem stripIter_eq_self_of_mat_pow_id {W g : Q} (hg : 0 < g) {k : Nat}
    (hmat : stripMat g ^ k = Mat3.id) (st : StripState) (hvy : st.vy ≠ 0) :
    stripIter W g k st = st := by
  have hvel := stripIter_vel W g st k
  dsimp only at hvel
  rw [hmat] at hvel
  have hvx : (stripIter W g k st).vx = st.vx := by
    have h := congrArg Vec3.x hvel; simp only [Mat3.id, Mat3.mulVec] at h; grind
  have hvy' : (stripIter W g k st).vy = st.vy := stripIter_vy W g st hg k
  have hu : (stripIter W g k st).u = st.u := by
    have h := congrArg Vec3.z hvel; simp only [Mat3.id, Mat3.mulVec] at h; grind
  have hinv := stripInvariant_iter W g st hvy hg k
  dsimp only [stripInvariant] at hinv
  rw [hvx, hvy', hu] at hinv
  have hx : (stripIter W g k st).x = st.x := by grind
  cases hst : stripIter W g k st
  cases st
  simp only [hst] at hx hvx hvy' hu
  subst hx; subst hvx; subst hvy'; subst hu
  rfl

/-- **Theorem 3(d) (Complete Rational Strip Periodicity Dichotomy):**
For any width `W` and mass parameter `γ > 0`:
1. Uniform spatial periodicity holds iff `γ ∈ {1/3, 1, 3}`.
2. At `γ = 1`, every orbit with `vy ≠ 0` has exact period 2 cycles (4 bounces).
3. At `γ ∈ {1/3, 3}`, every orbit with `vy ≠ 0` has exact period 3 cycles (6 bounces).
4. For `γ ∉ {1/3, 1, 3}`, NO orbit with `(vx, u) ≠ (0, 0)` is ever periodic. -/
theorem strip_rational_periodicity_iff (W g : Q) (hg : 0 < g) :
    ((∃ k, 1 ≤ k ∧ ∀ st : StripState, st.vy ≠ 0 → stripIter W g k st = st) ↔
      (g = 1 / 3 ∨ g = 1 ∨ g = 3)) ∧
    (g = 1 → ∀ st : StripState, st.vy ≠ 0 → stripIter W g 2 st = st) ∧
    ((g = 1 / 3 ∨ g = 3) → ∀ st : StripState, st.vy ≠ 0 → stripIter W g 3 st = st) ∧
    ((g ≠ 1 / 3 ∧ g ≠ 1 ∧ g ≠ 3) →
      ∀ k, 1 ≤ k → ∀ st : StripState, (st.vx ≠ 0 ∨ st.u ≠ 0) → stripIter W g k st ≠ st) := by
  have h2_id : g = 1 → stripMat g ^ 2 = Mat3.id := by
    intro hg1
    apply (twoWall_sq_eq_id_iff (c1 := 0) (s1 := -1) (c2 := 0) (s2 := 1)
      (by decide) (by decide) (by decide) hg).mpr
    grind
  have h3_id : (g = 1 / 3 ∨ g = 3) → stripMat g ^ 3 = Mat3.id := by
    intro hbr
    apply (twoWall_cube_eq_id_iff (c1 := 0) (s1 := -1) (c2 := 0) (s2 := 1)
      (by decide) (by decide) (by decide) hg).mpr
    rcases hbr with h13 | h3
    · right; grind
    · left; grind
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨k, hk, hall⟩
    have htest := hall ⟨0, 1, 1, 0⟩ (by decide)
    exact strip_nonzero_periodic_forces_gamma hg hk (Or.inl (by decide)) htest
  · rintro (h13 | h1 | h3)
    · exact ⟨3, by omega, fun st hvy => stripIter_eq_self_of_mat_pow_id hg (h3_id (Or.inl h13)) st hvy⟩
    · exact ⟨2, by omega, fun st hvy => stripIter_eq_self_of_mat_pow_id hg (h2_id h1) st hvy⟩
    · exact ⟨3, by omega, fun st hvy => stripIter_eq_self_of_mat_pow_id hg (h3_id (Or.inr h3)) st hvy⟩
  · intro hg1 st hvy
    exact stripIter_eq_self_of_mat_pow_id hg (h2_id hg1) st hvy
  · intro hbr st hvy
    exact stripIter_eq_self_of_mat_pow_id hg (h3_id hbr) st hvy
  · rintro ⟨h1, h2, h3⟩ k hk st hnz hper
    rcases strip_nonzero_periodic_forces_gamma hg hk hnz hper with rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl

end Billiards.NoSlip
