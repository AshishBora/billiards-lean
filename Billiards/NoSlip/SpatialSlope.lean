/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Theorem 4: Universal `(-1)^m` Spatial Return Slope & Automatic Odd-Cycle Involution

Formalizes the exact 2D ray-wall leg derivative and proves:
- `cross_dot_identity`: `(t_j · t_i)(n_j · v) - (n_j · t_i)(t_j · v) = n_i · v` for unit
  normals/tangents `t = (-n_y, n_x)`.
- `legSlope_eq_normal_ratio`: exact simplification of the 1D arc-length Jacobian to
  `(n_i · v) / (n_j · v)`.
- `cycle_return_slope_eq_neg_one_pow`: for any `m`-bounce velocity-closing list of walls and
  velocities satisfying normal elasticity `n_{r+1} · v_{r+1} = -(n_{r+1} · v_r) ≠ 0`,
  the product of leg slopes equals `(-1 : Q)^m`.
- `odd_cycle_affine_involution`: for odd `m`, any affine map `F(s) = (-1)^m s + c` satisfies
  `F(F(s)) = s` for all `s`.
-/

namespace Billiards.NoSlip

/-- 2D vector over `Q`. -/
structure Vec2 where
  x : Q
  y : Q
  deriving DecidableEq

namespace Vec2

def dot (u v : Vec2) : Q := u.x * v.x + u.y * v.y

/-- Positively oriented unit tangent `t = (-n_y, n_x)` associated to inward normal `n = (n_x, n_y)`. -/
def tangent (n : Vec2) : Vec2 := ⟨-n.y, n.x⟩

/-- Exact 2D ray-wall leg Jacobian `∂s_j / ∂s_i` computed directly from the ray intersection formula:
`t_j · (t_i - ((n_j · t_i) / (n_j · v)) v)`. -/
def legSlopeRaw (ni nj v : Vec2) : Q :=
  let ti := tangent ni
  let tj := tangent nj
  dot tj ti - (dot nj ti / dot nj v) * dot tj v

/-- Simplified normal-velocity ratio `(n_i · v) / (n_j · v)`. -/
def legSlope (ni nj v : Vec2) : Q :=
  dot ni v / dot nj v

end Vec2

/-- **2D Cross-Product Identity:** For any unit normal `n_j` (`n_j · n_j = 1`) and any `n_i, v`,
`(t_j · t_i)(n_j · v) - (n_j · t_i)(t_j · v) = n_i · v`. -/
theorem cross_dot_identity (ni nj v : Vec2) (hnj : Vec2.dot nj nj = 1) :
    Vec2.dot (Vec2.tangent nj) (Vec2.tangent ni) * Vec2.dot nj v -
    Vec2.dot nj (Vec2.tangent ni) * Vec2.dot (Vec2.tangent nj) v =
    Vec2.dot ni v := by
  cases ni; cases nj; cases v
  simp only [Vec2.dot, Vec2.tangent] at hnj ⊢
  grind

/-- The ray-intersection leg Jacobian `legSlopeRaw` simplifies identically to
`legSlope ni nj v = (n_i · v) / (n_j · v)`. -/
theorem legSlopeRaw_eq_legSlope (ni nj v : Vec2) (hnj : Vec2.dot nj nj = 1)
    (hden : Vec2.dot nj v ≠ 0) :
    Vec2.legSlopeRaw ni nj v = Vec2.legSlope ni nj v := by
  unfold Vec2.legSlopeRaw Vec2.legSlope
  have hid := cross_dot_identity ni nj v hnj
  grind

private def cycleSlopeProdAux (m : Nat) (normals vels : Nat → Vec2) : Nat → Q
  | 0 => 1
  | j + 1 =>
    cycleSlopeProdAux m normals vels j *
      Vec2.legSlope (normals j) (normals ((j + 1) % m)) (vels j)

/-- Product of leg slopes along a cyclic sequence of `m` walls and velocities.
Here `normals r` is the inward normal of wall `r` (mod `m`), and `vels r` is the
post-collision velocity leaving wall `r` toward wall `r + 1`. -/
def cycleSlopeProd (m : Nat) (normals vels : Nat → Vec2) : Q :=
  match m with
  | 0 => 1
  | k + 1 => cycleSlopeProdAux (k + 1) normals vels (k + 1)

private theorem telescoping_prod (m : Nat) (normals vels : Nat → Vec2)
    (helastic : ∀ r, r < m →
      Vec2.dot (normals ((r + 1) % m)) (vels ((r + 1) % m)) =
        -(Vec2.dot (normals ((r + 1) % m)) (vels r)))
    (hnonzero : ∀ r, r < m → Vec2.dot (normals ((r + 1) % m)) (vels r) ≠ 0) :
    ∀ k, k ≤ m →
      cycleSlopeProdAux m normals vels k * Vec2.dot (normals (k % m)) (vels (k % m)) =
        ((-1 : Q) ^ k) * Vec2.dot (normals 0) (vels 0) := by
  intro k hk
  induction k with
  | zero =>
    simp only [cycleSlopeProdAux, Nat.zero_mod, Q.pow_zero, Q.one_mul]
  | succ j ih =>
    have hj_lt : j < m := by omega
    have hj_le : j ≤ m := by omega
    have hmod_j : j % m = j := Nat.mod_eq_of_lt hj_lt
    have ih' := ih hj_le
    rw [hmod_j] at ih'
    have hel := helastic j hj_lt
    have hnz := hnonzero j hj_lt
    simp only [cycleSlopeProdAux]
    rw [hel]
    unfold Vec2.legSlope
    rw [Q.pow_succ]
    grind

/-- **Theorem 4 (Universal `(-1)^m` Spatial Return Slope):**
For any `m`-bounce (`m ≥ 1`) velocity-closing sequence of walls `normals` and velocities `vels`
satisfying normal elasticity `n_{r+1} · v_{r+1} = -(n_{r+1} · v_r) ≠ 0` (indices mod `m`),
the product of leg slopes equals `(-1 : Q)^m`. -/
theorem cycle_return_slope_eq_neg_one_pow (m : Nat) (hm : 1 ≤ m) (normals vels : Nat → Vec2)
    (helastic : ∀ r, r < m →
      Vec2.dot (normals ((r + 1) % m)) (vels ((r + 1) % m)) =
        -(Vec2.dot (normals ((r + 1) % m)) (vels r)))
    (hnonzero : ∀ r, r < m → Vec2.dot (normals ((r + 1) % m)) (vels r) ≠ 0) :
    cycleSlopeProd m normals vels = (-1 : Q) ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    have htel := telescoping_prod (k + 1) normals vels helastic hnonzero (k + 1) (Nat.le_refl _)
    rw [Nat.mod_self] at htel
    have hnz0 : Vec2.dot (normals 0) (vels 0) ≠ 0 := by
      have hel_last := helastic k (by omega)
      have hnz_last := hnonzero k (by omega)
      rw [Nat.mod_self] at hel_last hnz_last
      rw [hel_last]
      intro hneg
      have : Vec2.dot (normals 0) (vels k) = 0 := by grind
      exact hnz_last this
    exact Q.mul_right_cancel hnz0 htel

/-- **Theorem 4 Corollary (Automatic Odd-Cycle Affine Involution):**
For any odd `m`, an affine map `F(s) = (-1)^m · s + c` satisfies `F(F(s)) = s` for all `s`. -/
theorem odd_cycle_affine_involution (m : Nat) (hodd : m % 2 = 1) (c s : Q) :
    let F : Q → Q := fun t => ((-1 : Q) ^ m) * t + c
    F (F s) = s := by
  have hpow : (-1 : Q) ^ m = -1 := by
    have h2k : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rcases h2k with ⟨k, rfl⟩
    induction k with
    | zero => simp [Q.pow_one]
    | succ j ih =>
      have heq : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [heq, Q.pow_succ, Q.pow_succ, ih (by omega)]
      grind
  dsimp only
  rw [hpow]
  grind

end Billiards.NoSlip
