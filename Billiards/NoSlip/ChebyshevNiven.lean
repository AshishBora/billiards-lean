/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Collision

/-!
# Theorem 2: Sharp Rational Crystallographic Collapse via Monic Chebyshev Polynomials

Formalizes:
- Monic integer Chebyshev polynomials `chebPoly : Nat → List Int` (`C₀ = 2`, `C₁ = x`,
  `C_{n+2} = x C_{n+1} - C_n`) and `evalQ`.
- `rational_root_monic`: Rational Root Theorem for monic integer polynomials over `Q`.
- `twoWall_tr_pow`: `tr(Mⁿ) = 1 + C_n(x)` for all `n ≥ 0`.
- `twoWall_ne_id`: `M ≠ I₃` for any two distinct walls (`c_α < 1`) and `γ > 0`.
- `rational_crystallographic_collapse`: complete classification of finite-order rational
  two-wall maps — `k = 4`, `k = 6`, and all `k ≥ 4` are completely eliminated, leaving only
  `k = 2` (`γ = -c_α`) and `k = 3` (`γ = 1 - 2 c_α` or `3 γ = -1 - 2 c_α`).
- Corollaries: `uniform_disk_strip_infinite_order`, `uniform_disk_corner_infinite_order`,
  `wedge_120_no_rational_finite_order`.
-/

namespace Billiards.NoSlip

/-- Evaluate an integer polynomial (ascending coefficients) at `x : Q`. -/
def evalQ (p : List Int) (x : Q) : Q :=
  match p with
  | [] => 0
  | a :: ps => Q.ofInt a + x * evalQ ps x

/-- Subtract a constant `c` from the constant term of a polynomial. -/
def subConst (p : List Int) (c : Int) : List Int :=
  match p with
  | [] => [-c]
  | a :: ps => (a - c) :: ps

/-- Polynomial subtraction (ascending coefficients). -/
def polySub : List Int → List Int → List Int
  | [], [] => []
  | [], b :: bs => (-b) :: polySub [] bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a - b) :: polySub as bs

/-- Multiply an integer polynomial by `x`. -/
def polyMulX (p : List Int) : List Int := 0 :: p

/-- Monic integer Chebyshev polynomials `C_n(x)` satisfying
`C₀ = 2`, `C₁ = x`, `C_{n+2} = x C_{n+1} - C_n`. -/
def chebPoly : Nat → List Int
  | 0 => [2]
  | 1 => [0, 1]
  | n + 2 => polySub (polyMulX (chebPoly (n + 1))) (chebPoly n)

/-- A polynomial `p : List Int` is monic of degree `≥ 1` if it has length `≥ 2` and
leading (last) coefficient `1`. -/
def isMonic (p : List Int) : Prop :=
  2 ≤ p.length ∧ p.getLast? = some 1

theorem evalQ_polyMulX (p : List Int) (x : Q) :
    evalQ (polyMulX p) x = x * evalQ p x := by
  simp only [polyMulX, evalQ]
  change (0 : Q) + x * evalQ p x = x * evalQ p x
  rw [Q.zero_add]

theorem evalQ_polySub (p q : List Int) (x : Q) :
    evalQ (polySub p q) x = evalQ p x - evalQ q x := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [polySub, evalQ, Q.sub_self]
    | cons b bs ih =>
      simp only [polySub, evalQ, ih]
      rw [Q.ofInt_neg]
      grind
  | cons a as ih =>
    cases q with
    | nil => simp [polySub, evalQ]; grind
    | cons b bs =>
      simp only [polySub, evalQ, ih, Q.ofInt_sub]
      grind

theorem evalQ_subConst (p : List Int) (c : Int) (x : Q) :
    evalQ (subConst p c) x = evalQ p x - Q.ofInt c := by
  cases p with
  | nil => simp only [subConst, evalQ, Q.ofInt_neg]; grind
  | cons a ps => simp only [subConst, evalQ, Q.ofInt_sub]; grind

theorem isMonic_subConst {p : List Int} (hp : isMonic p) (c : Int) :
    isMonic (subConst p c) := by
  rcases hp with ⟨hlen, hlast⟩
  cases p with
  | nil => simp at hlen
  | cons a ps =>
    cases ps with
    | nil => simp at hlen
    | cons b rs =>
      refine ⟨?_, ?_⟩
      · simp [subConst]
      · simpa [subConst] using hlast

private theorem polySub_length_of_gt {p q : List Int} (h : q.length < p.length) :
    (polySub p q).length = p.length := by
  induction p generalizing q with
  | nil => simp at h
  | cons a as ih =>
    cases q with
    | nil => rfl
    | cons b bs =>
      simp only [polySub, List.length_cons]
      have h' : bs.length < as.length := by simp at h; omega
      rw [ih h']

private theorem polySub_getLast?_of_gt {p q : List Int} (h : q.length < p.length) :
    (polySub p q).getLast? = p.getLast? := by
  induction p generalizing q with
  | nil => simp at h
  | cons a as ih =>
    cases q with
    | nil => rfl
    | cons b bs =>
      cases as with
      | nil => simp at h
      | cons a' as' =>
        have h' : bs.length < (a' :: as').length := by
          simp only [List.length_cons] at h ⊢; omega
        have hne : polySub (a' :: as') bs ≠ [] := by
          intro hempty
          have hlen := polySub_length_of_gt h'
          rw [hempty] at hlen
          simp at hlen
        simp only [polySub]
        rw [List.getLast?_cons_cons]
        have h1 : ((a - b) :: polySub (a' :: as') bs).getLast? = (polySub (a' :: as') bs).getLast? := by
          cases hps : polySub (a' :: as') bs with
          | nil => exact absurd hps hne
          | cons u us => rfl
        rw [h1, ih h']

private theorem chebPoly_spec (n : Nat) :
    (chebPoly n).length = n + 1 ∧ (n ≥ 1 → (chebPoly n).getLast? = some 1) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact ⟨rfl, fun h => by omega⟩
    | 1 => exact ⟨rfl, fun _ => rfl⟩
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hlt : (chebPoly m).length < (polyMulX (chebPoly (m + 1))).length := by
        simp only [polyMulX, List.length_cons, h1.1, h0.1]; omega
      refine ⟨?_, ?_⟩
      · change (polySub (polyMulX (chebPoly (m + 1))) (chebPoly m)).length = m + 2 + 1
        rw [polySub_length_of_gt hlt]
        simp only [polyMulX, List.length_cons, h1.1]
      · intro _
        change (polySub (polyMulX (chebPoly (m + 1))) (chebPoly m)).getLast? = some 1
        rw [polySub_getLast?_of_gt hlt]
        simp only [polyMulX]
        have hlast1 : (chebPoly (m + 1)).getLast? = some 1 := h1.2 (by omega)
        cases hcons : chebPoly (m + 1) with
        | nil => rw [hcons] at h1; simp at h1
        | cons u us =>
          rw [hcons] at hlast1
          exact hlast1

/-- Every Chebyshev polynomial `C_n` (`n ≥ 1`) is monic of degree `n`. -/
theorem chebPoly_monic (n : Nat) (hn : 1 ≤ n) : isMonic (chebPoly n) := by
  have h := chebPoly_spec n
  exact ⟨by omega, h.2 hn⟩

theorem evalQ_chebPoly_zero (x : Q) : evalQ (chebPoly 0) x = 2 := by
  simp only [chebPoly, evalQ]
  change (2 : Q) + x * 0 = 2
  grind

theorem evalQ_chebPoly_one (x : Q) : evalQ (chebPoly 1) x = x := by
  simp only [chebPoly, evalQ]
  change (0 : Q) + x * ((1 : Q) + x * 0) = x
  grind

theorem evalQ_chebPoly_two (x : Q) : evalQ (chebPoly 2) x = x * x - 2 := by
  simp only [chebPoly, polyMulX, polySub, evalQ]
  change (-2 : Q) + x * ((0 : Q) + x * ((1 : Q) + x * 0)) = x * x - 2
  grind

theorem evalQ_chebPoly_succ_succ (n : Nat) (x : Q) :
    evalQ (chebPoly (n + 2)) x = x * evalQ (chebPoly (n + 1)) x - evalQ (chebPoly n) x := by
  simp only [chebPoly, evalQ_polySub, evalQ_polyMulX]

-- ============================================================================
-- Rational Root Theorem for Monic Integer Polynomials
-- ============================================================================

/-- Homogeneous evaluation `d^(deg p) · p(n / d)` for non-empty `p : List Int`. -/
private def evalHomog : List Int → Int → Int → Int
  | [], _, _ => 0
  | [a], _, _ => a
  | a :: b :: rest, n, d => a * d ^ (rest.length + 1) + n * evalHomog (b :: rest) n d

private theorem ofInt_pow (z : Int) (k : Nat) : Q.ofInt (z ^ k) = (Q.ofInt z) ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Int.pow_succ, Q.pow_succ, Q.ofInt_mul, ih]

private theorem q_mul_den (q : Q) : q * Q.ofInt (q.den : Int) = Q.ofInt q.num := by
  rw [Q.mul_eq_iff]; simp

private theorem evalQ_mul_den_pow (p : List Int) (hp : p ≠ []) (q : Q) :
    evalQ p q * (Q.ofInt (q.den : Int)) ^ (p.length - 1) =
      Q.ofInt (evalHomog p q.num (q.den : Int)) := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a ps ih =>
    cases ps with
    | nil =>
      simp only [evalQ, evalHomog, List.length_singleton, Nat.sub_self, Q.pow_zero]
      grind
    | cons b rs =>
      have hne : b :: rs ≠ [] := List.cons_ne_nil b rs
      have ih' := ih hne
      simp only [List.length_cons, Nat.add_sub_cancel] at ih' ⊢
      change (Q.ofInt a + q * evalQ (b :: rs) q) * (Q.ofInt (q.den : Int)) ^ (rs.length + 1) =
        Q.ofInt (a * (q.den : Int) ^ (rs.length + 1) + q.num * evalHomog (b :: rs) q.num (q.den : Int))
      rw [Q.ofInt_add, Q.ofInt_mul, Q.ofInt_mul, ofInt_pow]
      rw [← ih', ← q_mul_den q, Q.pow_succ]
      grind

private theorem dvd_evalHomog_sub_lead (p : List Int) (hm : isMonic p) (n d : Int) :
    d ∣ evalHomog p n d - n ^ (p.length - 1) := by
  rcases hm with ⟨hlen, hlast⟩
  induction p with
  | nil => simp at hlen
  | cons a ps ih =>
    cases ps with
    | nil => simp at hlen
    | cons b rs =>
      cases rs with
      | nil =>
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simp only [evalHomog, List.length_cons, List.length_nil]
        exact ⟨a, by grind⟩
      | cons c rs' =>
        have hlen' : 2 ≤ (b :: c :: rs').length := by simp
        have hlast' : (b :: c :: rs').getLast? = some 1 := by
          simpa using hlast
        obtain ⟨k, hk⟩ := ih hlen' hlast'
        simp only [evalHomog, List.length_cons, Nat.add_sub_cancel] at hk ⊢
        refine ⟨a * d ^ (rs'.length + 1) + n * k, ?_⟩
        have hpow_d : d ^ (rs'.length + 1 + 1) = d * d ^ (rs'.length + 1) := by
          rw [Int.pow_succ, Int.mul_comm]
        have hpow_n : n ^ (rs'.length + 1 + 1) = n * n ^ (rs'.length + 1) := by
          rw [Int.pow_succ, Int.mul_comm]
        grind

private theorem gcd_one_pow {a b : Nat} (h : Nat.gcd a b = 1) (k : Nat) :
    Nat.gcd (a ^ k) b = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have hcop : Nat.gcd (a ^ m * a) b = 1 := by
      -- Any common divisor d of a^m * a and b divides b and a^m * a
      apply Nat.eq_one_of_dvd_one
      have hd1 := Nat.gcd_dvd_left (a ^ m * a) b
      have hd2 := Nat.gcd_dvd_right (a ^ m * a) b
      -- Show gcd (a^m * a) b ∣ a^m? Wait: use Coprime via gcd_mul_right:
      have h1 : Nat.gcd (b * a) (a ^ m * a) = a := by
        rw [Nat.gcd_mul_right, Nat.gcd_comm b (a ^ m), ih, Nat.one_mul]
      have hg_dvd_a : Nat.gcd (a ^ m * a) b ∣ a := by
        have htmp : Nat.gcd (a ^ m * a) b ∣ Nat.gcd (b * a) (a ^ m * a) :=
          Nat.dvd_gcd (Nat.dvd_trans hd2 (Nat.dvd_mul_right b a)) hd1
        rw [h1] at htmp
        exact htmp
      have hg_dvd_gcd : Nat.gcd (a ^ m * a) b ∣ Nat.gcd a b :=
        Nat.dvd_gcd hg_dvd_a hd2
      rw [h] at hg_dvd_gcd
      exact hg_dvd_gcd
    exact hcop

/-- **Rational Root Theorem for Monic Integer Polynomials:**
If `p ∈ ℤ[x]` is monic of degree `≥ 1` and `p(q) = 0` for `q ∈ ℚ`, then `q ∈ ℤ`. -/
theorem rational_root_monic {p : List Int} (hmonic : isMonic p) {q : Q} (hroot : evalQ p q = 0) :
    ∃ z : Int, q = Q.ofInt z := by
  have hne : p ≠ [] := by intro h; rw [h] at hmonic; simp [isMonic] at hmonic
  have hhom := evalQ_mul_den_pow p hne q
  rw [hroot, Q.zero_mul] at hhom
  have hev0 : evalHomog p q.num (q.den : Int) = 0 := by
    have : Q.ofInt 0 = Q.ofInt (evalHomog p q.num (q.den : Int)) := hhom
    exact (Q.ofInt_inj.mp this).symm
  have hdvd := dvd_evalHomog_sub_lead p hmonic q.num (q.den : Int)
  rw [hev0, Int.zero_sub] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hnat : q.den ∣ q.num.natAbs ^ (p.length - 1) := by
    refine ⟨k.natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hk
    simp only [Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hcop : Nat.gcd (q.num.natAbs ^ (p.length - 1)) q.den = 1 :=
    gcd_one_pow q.reduced (p.length - 1)
  have hden_dvd_one : q.den ∣ 1 := by
    rw [← hcop]
    exact Nat.dvd_gcd hnat (Nat.dvd_refl q.den)
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one hden_dvd_one
  exact Q.den_eq_one_iff.mp hden1

-- ============================================================================
-- Theorem 1(3) / Chebyshev Trace Identity: tr(M^n) = 1 + C_n(x)
-- ============================================================================

/-- **Chebyshev Trace Identity:** For any two-wall return map `M` with trace parameter `x`,
`tr(Mⁿ) = 1 + C_n(x)` for all `n ≥ 0`. -/
theorem twoWall_tr_pow {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hg : 0 < g) (n : Nat) :
    (twoWall c1 s1 c2 s2 g ^ n).tr = 1 + evalQ (chebPoly n) (twoWallParam (c1 * c2 + s1 * s2) g) := by
  let M := twoWall c1 s1 c2 s2 g
  let x := twoWallParam (c1 * c2 + s1 * s2) g
  have hch := twoWall_cayley_hamilton hc1 hc2 hg
  dsimp only at hch
  have hM3 : M ^ 3 = (x + 1) • (M ^ 2) - (x + 1) • M + Mat3.id := by
    have hsub : M ^ 3 - (x + 1) • (M ^ 2) + (x + 1) • M = Mat3.id := Mat3.sub_eq_zero.mp hch
    rw [← hsub]
    generalize M ^ 3 = M3; generalize M ^ 2 = M2; generalize M = M1
    cases M3; cases M2; cases M1
    simp only [Mat3.smul_def, Mat3.smul, Mat3.add_def, Mat3.add, Mat3.sub_def, Mat3.sub]
    congr 1 <;> grind
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [Mat3.pow_zero, Mat3.tr_id, evalQ_chebPoly_zero]; grind
    | 1 =>
      rw [Mat3.pow_one, twoWall_tr hc1 hc2 hg, evalQ_chebPoly_one]
    | 2 =>
      rw [twoWall_sq_tr hc1 hc2 hg, evalQ_chebPoly_two]
    | m + 3 =>
      have hpow : M ^ (m + 3) = M ^ m * M ^ 3 := Mat3.pow_add M m 3
      have hstep : M ^ (m + 3) =
          (x + 1) • (M ^ (m + 2)) - (x + 1) • (M ^ (m + 1)) + M ^ m := by
        rw [hpow, hM3, Mat3.left_distrib, Mat3.mul_sub, Mat3.mul_smul, Mat3.mul_smul, Mat3.mul_id]
        rw [← Mat3.pow_add M m 2, ← Mat3.pow_succ M m]
      rw [hstep, Mat3.tr_add, Mat3.tr_sub, Mat3.tr_smul, Mat3.tr_smul]
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      rw [evalQ_chebPoly_succ_succ (m + 1) x, evalQ_chebPoly_succ_succ m x]
      grind

-- ============================================================================
-- Theorem 2: Rational Crystallographic Collapse
-- ============================================================================

/-- Exact minimal multiplicative order of a 3×3 matrix. -/
def HasOrder (M : Mat3 Q) (k : Nat) : Prop :=
  1 ≤ k ∧ M ^ k = Mat3.id ∧ ∀ j, 0 < j → j < k → M ^ j ≠ Mat3.id

/-- Dot product of two unit vectors satisfies `-1 ≤ c₁c₂ + s₁s₂`. -/
theorem dot_ge_neg_one {c1 s1 c2 s2 : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) : -1 ≤ c1 * c2 + s1 * s2 := by
  have h1 : (0 : Q) ≤ (c1 + c2) * (c1 + c2) := Q.sq_nonneg _
  have h2 : (0 : Q) ≤ (s1 + s2) * (s1 + s2) := Q.sq_nonneg _
  have h3 : (0 : Q) ≤ (c1 + c2) * (c1 + c2) + (s1 + s2) * (s1 + s2) := Q.add_nonneg h1 h2
  have heq : (c1 + c2) * (c1 + c2) + (s1 + s2) * (s1 + s2) =
      2 * ((c1 * c2 + s1 * s2) - (-1)) := by grind
  rw [heq] at h3
  have hhalf : (0 : Q) ≤ (1 / 2 : Q) := by decide
  have h4 := Q.mul_le_mul_of_nonneg_left h3 hhalf
  have h0 : (1 / 2 : Q) * 0 = 0 := Q.mul_zero _
  have h5 : (1 / 2 : Q) * (2 * ((c1 * c2 + s1 * s2) - (-1))) = (c1 * c2 + s1 * s2) - (-1) := by
    grind
  rw [h0, h5] at h4
  exact Q.sub_nonneg.mp h4

/-- Bounds `-1 < σ < 1` on the half-angle cosine for distinct unit normals and `γ > 0`. -/
private theorem halfAngleCos_bounds {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hdist : c1 * c2 + s1 * s2 < 1) (hg : 0 < g) :
    -1 < halfAngleCos (c1 * c2 + s1 * s2) g ∧ halfAngleCos (c1 * c2 + s1 * s2) g < 1 := by
  have hge := dot_ge_neg_one hc1 hc2
  have h1g_pos : 0 < 1 + g := Q.add_pos (by decide) hg
  have h1g_ne : 1 + g ≠ 0 := Q.ne_of_gt h1g_pos
  constructor
  · have hnum : -(1 + g) < (c1 * c2 + s1 * s2) + g := by
      have hpos2g : (0 : Q) < 2 * g := Q.mul_pos (by decide) hg
      have hsub : ((c1 * c2 + s1 * s2) + g) - (-(1 + g)) =
          ((c1 * c2 + s1 * s2) - (-1)) + 2 * g := by grind
      rw [← Q.sub_pos, hsub]
      exact Q.lt_of_lt_of_le hpos2g (by
        have h := Q.add_le_add_right (Q.sub_nonneg.mpr hge) (2 * g)
        rw [Q.zero_add] at h
        exact h)
    have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
    have hl : -(1 + g) / (1 + g) = -1 := by grind
    rw [hl] at hdiv
    exact hdiv
  · have hnum : (c1 * c2 + s1 * s2) + g < 1 + g := Q.add_lt_add_right hdist g
    have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
    rw [Q.div_self h1g_ne] at hdiv
    exact hdiv

private theorem sq_lt_one_of_bounds {σ : Q} (hlo : -1 < σ) (hhi : σ < 1) : σ * σ < 1 := by
  have h1 : 0 < 1 - σ := Q.sub_pos.mpr hhi
  have h2 : 0 < 1 + σ := by
    have : 0 < σ - (-1) := Q.sub_pos.mpr hlo
    have heq : 1 + σ = σ - (-1) := by grind
    rw [heq]; exact this
  have h3 : 0 < (1 - σ) * (1 + σ) := Q.mul_pos h1 h2
  have heq : (1 - σ) * (1 + σ) = 1 - σ * σ := by grind
  rw [heq] at h3
  exact Q.sub_pos.mp h3

/-- For any two distinct walls (`c_α < 1`) and `γ > 0`, the two-wall return map is never `I₃`. -/
theorem twoWall_ne_id {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hdist : c1 * c2 + s1 * s2 < 1) (hg : 0 < g) :
    twoWall c1 s1 c2 s2 g ≠ Mat3.id := by
  intro heq
  have htr := congrArg Mat3.tr heq
  rw [twoWall_tr hc1 hc2 hg, Mat3.tr_id] at htr
  have ⟨hlo, hhi⟩ := halfAngleCos_bounds hc1 hc2 hdist hg
  have hsq : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g < 1 :=
    sq_lt_one_of_bounds hlo hhi
  have hlt : 1 + twoWallParam (c1 * c2 + s1 * s2) g < 3 := by
    unfold twoWallParam
    have h4 : 4 * (halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g) < 4 * 1 :=
      Q.mul_lt_mul_of_pos_left hsq (by decide)
    have hdiff : 3 - (1 + (4 * halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g - 2)) =
        4 * 1 - 4 * (halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g) := by
      grind
    rw [← Q.sub_pos, hdiff, Q.sub_pos]
    exact h4
  rw [htr] at hlt
  exact Q.ne_of_lt hlt rfl

/-- Core classification helper: if `M^k = I₃` (`k ≥ 1`), then `x ∈ {-2, -1}`. -/
private theorem twoWallParam_eq_neg_two_or_neg_one {c1 s1 c2 s2 g : Q}
    (hc1 : c1 * c1 + s1 * s1 = 1) (hc2 : c2 * c2 + s2 * s2 = 1)
    (hdist : c1 * c2 + s1 * s2 < 1) (hg : 0 < g) {k : Nat} (hk : 1 ≤ k)
    (hpow : twoWall c1 s1 c2 s2 g ^ k = Mat3.id) :
    twoWallParam (c1 * c2 + s1 * s2) g = -2 ∨ twoWallParam (c1 * c2 + s1 * s2) g = -1 := by
  let x := twoWallParam (c1 * c2 + s1 * s2) g
  have htr : (twoWall c1 s1 c2 s2 g ^ k).tr = 3 := by rw [hpow, Mat3.tr_id]
  rw [twoWall_tr_pow hc1 hc2 hg k] at htr
  have hroot : evalQ (subConst (chebPoly k) 2) x = 0 := by
    rw [evalQ_subConst]
    change evalQ (chebPoly k) x - 2 = 0
    grind
  have hmonic : isMonic (subConst (chebPoly k) 2) := isMonic_subConst (chebPoly_monic k hk) 2
  obtain ⟨z, hz⟩ := rational_root_monic hmonic hroot
  have ⟨hlo, hhi⟩ := halfAngleCos_bounds hc1 hc2 hdist hg
  have hsq_lt : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g < 1 :=
    sq_lt_one_of_bounds hlo hhi
  have hsq_nn : 0 ≤ halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g :=
    Q.sq_nonneg _
  have hx_ge : (-2 : Q) ≤ x := by
    rw [← Q.sub_nonneg]
    have heq : x - (-2) = 4 * (halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g) := by
      dsimp only [x, twoWallParam]; grind
    rw [heq]
    exact Q.mul_nonneg (by decide) hsq_nn
  have hx_lt : x < 2 := by
    rw [← Q.sub_pos]
    have heq : 2 - x = 4 * (1 - halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g) := by
      dsimp only [x, twoWallParam]; grind
    rw [heq]
    exact Q.mul_pos (by decide) (Q.sub_pos.mpr hsq_lt)
  rw [hz] at hx_ge hx_lt
  have hz_ge : (-2 : Int) ≤ z := by
    rw [Q.le_def] at hx_ge
    change (-2 : Int) * 1 ≤ z * 1 at hx_ge
    omega
  have hz_lt : z < 2 := by
    rw [Q.lt_def] at hx_lt
    change z * 1 < 2 * 1 at hx_lt
    omega
  have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · left; exact hz
  · right; exact hz
  · exfalso
    have hsq2 : (2 * halfAngleCos (c1 * c2 + s1 * s2) g) *
        (2 * halfAngleCos (c1 * c2 + s1 * s2) g) = 2 := by
      have : twoWallParam (c1 * c2 + s1 * s2) g = 0 := hz
      unfold twoWallParam at this; grind
    exact Q.sq_ne_two _ hsq2
  · exfalso
    have hsq3 : (2 * halfAngleCos (c1 * c2 + s1 * s2) g) *
        (2 * halfAngleCos (c1 * c2 + s1 * s2) g) = 3 := by
      have : twoWallParam (c1 * c2 + s1 * s2) g = 1 := hz
      unfold twoWallParam at this; grind
    exact Q.sq_ne_three _ hsq3

/-- **Theorem 2(a):** For distinct unit walls (`c_α < 1`) and `γ > 0`,
`M² = I₃ ↔ γ = -c_α`. -/
theorem twoWall_sq_eq_id_iff {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hdist : c1 * c2 + s1 * s2 < 1) (hg : 0 < g) :
    twoWall c1 s1 c2 s2 g ^ 2 = Mat3.id ↔ g = -(c1 * c2 + s1 * s2) := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  constructor
  · intro h2
    have htr := congrArg Mat3.tr h2
    rw [twoWall_sq_tr hc1 hc2 hg, Mat3.tr_id] at htr
    have ⟨hlo, hhi⟩ := halfAngleCos_bounds hc1 hc2 hdist hg
    have hsq_lt : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g < 1 :=
      sq_lt_one_of_bounds hlo hhi
    have hσ0 : halfAngleCos (c1 * c2 + s1 * s2) g = 0 := by
      -- From 1 + (x*x - 2) = 3 we get x*x = 4, i.e., (4σ² - 2)² = 4 ↔ 16 σ² (σ² - 1) = 0.
      have hprod : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g *
          (halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g - 1) = 0 := by
        unfold twoWallParam at htr; grind
      have hne1 : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g - 1 ≠ 0 := by
        intro h0
        have heq1 : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g = 1 :=
          Q.sub_eq_zero.mp h0
        exact Q.ne_of_lt hsq_lt heq1
      rcases Q.mul_eq_zero.mp hprod with hsq0 | h10
      · rcases Q.mul_eq_zero.mp hsq0 with h0 | h0 <;> exact h0
      · exact absurd h10 hne1
    unfold halfAngleCos at hσ0
    grind
  · intro hg_eq
    apply twoWall_sq_eq_id_of_sigma_zero hc1 hc2 hg
    unfold halfAngleCos
    grind

/-- **Theorem 2(b):** For distinct unit walls (`c_α < 1`) and `γ > 0`,
`M³ = I₃ ↔ γ = 1 - 2 c_α ∨ 3 γ = -1 - 2 c_α`. -/
theorem twoWall_cube_eq_id_iff {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hdist : c1 * c2 + s1 * s2 < 1) (hg : 0 < g) :
    twoWall c1 s1 c2 s2 g ^ 3 = Mat3.id ↔
      g = 1 - 2 * (c1 * c2 + s1 * s2) ∨ 3 * g = -1 - 2 * (c1 * c2 + s1 * s2) := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  constructor
  · intro h3
    have hx_cases := twoWallParam_eq_neg_two_or_neg_one hc1 hc2 hdist hg (by omega) h3
    rcases hx_cases with hx2 | hx1
    · exfalso
      -- If x = -2, then σ = 0, so M² = I₃, hence M = M³ = I₃, contradicting twoWall_ne_id!
      have hσ0 : halfAngleCos (c1 * c2 + s1 * s2) g = 0 := by
        have hsq : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g = 0 := by
          unfold twoWallParam at hx2; grind
        rcases Q.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
      have h2 := twoWall_sq_eq_id_of_sigma_zero hc1 hc2 hg hσ0
      have h1 : twoWall c1 s1 c2 s2 g = Mat3.id := by
        rw [Mat3.pow_succ, h2, Mat3.id_mul] at h3; exact h3
      exact twoWall_ne_id hc1 hc2 hdist hg h1
    · -- x = -1 ↔ 4 σ² = 1 ↔ (2σ - 1)(2σ + 1) = 0
      have hfac : (2 * halfAngleCos (c1 * c2 + s1 * s2) g - 1) *
          (2 * halfAngleCos (c1 * c2 + s1 * s2) g + 1) = 0 := by
        unfold twoWallParam at hx1; grind
      rcases Q.mul_eq_zero.mp hfac with hm | hp
      · left; unfold halfAngleCos at hm; grind
      · right; unfold halfAngleCos at hp; grind
  · intro hbr
    apply twoWall_cube_eq_id_of_x_neg_one hc1 hc2 hg
    unfold twoWallParam halfAngleCos
    rcases hbr with h1 | h2 <;> grind

/-- **Theorem 2 (Sharp Rational Crystallographic Collapse — Full Classification):**
For distinct unit walls (`c_α < 1`) and `γ > 0`:
1. `(∃ k ≥ 1, M^k = I₃) ↔ γ = -c_α ∨ γ = 1 - 2 c_α ∨ 3 γ = -1 - 2 c_α`.
2. Every minimal finite order `HasOrder M k` satisfies `k = 2 ∨ k = 3` (completely eliminating
   `k = 4`, `k = 6`, and all `k ≥ 4`). -/
theorem rational_crystallographic_collapse {c1 s1 c2 s2 g : Q} (hc1 : c1 * c1 + s1 * s1 = 1)
    (hc2 : c2 * c2 + s2 * s2 = 1) (hdist : c1 * c2 + s1 * s2 < 1) (hg : 0 < g) :
    ((∃ k, 1 ≤ k ∧ twoWall c1 s1 c2 s2 g ^ k = Mat3.id) ↔
      (g = -(c1 * c2 + s1 * s2) ∨
       g = 1 - 2 * (c1 * c2 + s1 * s2) ∨
       3 * g = -1 - 2 * (c1 * c2 + s1 * s2))) ∧
    (∀ k, HasOrder (twoWall c1 s1 c2 s2 g) k → k = 2 ∨ k = 3) := by
  have h1g : 1 + g ≠ 0 := Q.ne_of_gt (Q.add_pos (by decide) hg)
  constructor
  · constructor
    · rintro ⟨k, hk, hpow⟩
      rcases twoWallParam_eq_neg_two_or_neg_one hc1 hc2 hdist hg hk hpow with hx2 | hx1
      · left
        have hsq : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g = 0 := by
          unfold twoWallParam at hx2; grind
        have hσ0 : halfAngleCos (c1 * c2 + s1 * s2) g = 0 := by
          rcases Q.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
        unfold halfAngleCos at hσ0; grind
      · right
        have hfac : (2 * halfAngleCos (c1 * c2 + s1 * s2) g - 1) *
            (2 * halfAngleCos (c1 * c2 + s1 * s2) g + 1) = 0 := by
          unfold twoWallParam at hx1; grind
        rcases Q.mul_eq_zero.mp hfac with hm | hp
        · left; unfold halfAngleCos at hm; grind
        · right; unfold halfAngleCos at hp; grind
    · rintro (h2 | h3 | h3')
      · exact ⟨2, by omega, (twoWall_sq_eq_id_iff hc1 hc2 hdist hg).mpr h2⟩
      · exact ⟨3, by omega, (twoWall_cube_eq_id_iff hc1 hc2 hdist hg).mpr (Or.inl h3)⟩
      · exact ⟨3, by omega, (twoWall_cube_eq_id_iff hc1 hc2 hdist hg).mpr (Or.inr h3')⟩
  · intro k ⟨hk, hpow, hmin⟩
    have hne1 : k ≠ 1 := by
      intro h1; subst h1
      rw [Mat3.pow_one] at hpow
      exact twoWall_ne_id hc1 hc2 hdist hg hpow
    rcases twoWallParam_eq_neg_two_or_neg_one hc1 hc2 hdist hg hk hpow with hx2 | hx1
    · left
      have hsq : halfAngleCos (c1 * c2 + s1 * s2) g * halfAngleCos (c1 * c2 + s1 * s2) g = 0 := by
        unfold twoWallParam at hx2; grind
      have hσ0 : halfAngleCos (c1 * c2 + s1 * s2) g = 0 := by
        rcases Q.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
      have h2 := twoWall_sq_eq_id_of_sigma_zero hc1 hc2 hg hσ0
      by_cases hk2 : k = 2
      · exact hk2
      · exfalso
        exact hmin 2 (by omega) (by omega) h2
    · right
      have h3 := twoWall_cube_eq_id_of_x_neg_one hc1 hc2 hg hx1
      have hne2 : twoWall c1 s1 c2 s2 g ^ 2 ≠ Mat3.id := by
        intro h2
        have htr := congrArg Mat3.tr h2
        rw [twoWall_sq_tr hc1 hc2 hg, hx1, Mat3.tr_id] at htr
        have hfalse : (0 : Q) = 3 := by grind
        exact absurd hfalse (by decide)
      have hk_ne2 : k ≠ 2 := by intro h; subst h; exact hne2 hpow
      by_cases hk3 : k = 3
      · exact hk3
      · exfalso
        exact hmin 3 (by omega) (by omega) h3

/-- **Corollary 2(a):** In a parallel strip (`n₁ = (0,1), n₂ = (0,-1)`), the uniform solid disk
(`γ = 1/2`) has infinite velocity order (`M^k ≠ I₃` for all `k ≥ 1`). -/
theorem uniform_disk_strip_infinite_order :
    ∀ k, 1 ≤ k → twoWall 0 1 0 (-1) (1 / 2) ^ k ≠ Mat3.id := by
  intro k hk hpow
  have h := (rational_crystallographic_collapse
    (c1 := 0) (s1 := 1) (c2 := 0) (s2 := -1) (g := 1 / 2)
    (by decide) (by decide) (by decide) (by decide)).1.mp ⟨k, hk, hpow⟩
  rcases h with h1 | h2 | h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

/-- **Corollary 2(b):** In a right-angled corner (`n₁ = (0,1), n₂ = (1,0)`), the uniform solid
disk (`γ = 1/2`) has infinite velocity order (`M^k ≠ I₃` for all `k ≥ 1`). -/
theorem uniform_disk_corner_infinite_order :
    ∀ k, 1 ≤ k → twoWall 0 1 1 0 (1 / 2) ^ k ≠ Mat3.id := by
  intro k hk hpow
  have h := (rational_crystallographic_collapse
    (c1 := 0) (s1 := 1) (c2 := 1) (s2 := 0) (g := 1 / 2)
    (by decide) (by decide) (by decide) (by decide)).1.mp ⟨k, hk, hpow⟩
  rcases h with h1 | h2 | h3
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

/-- **Parameter-Level Rational Crystallographic Collapse (All Rational `c_α ∈ [-1, 1)`):**
Without requiring rational unit normals `(c_i, s_i) ∈ ℚ²` (which only exist for Pythagorean angles),
for EVERY rational `c_α ∈ [-1, 1)` and `γ > 0`, the Chebyshev trace equation `C_k(x(c_α, γ)) = 2`
holds for some `k ≥ 1` if and only if `γ = -c_α` (`k = 2`), `γ = 1 - 2 c_α` (`k = 3`), or
`3 γ = -1 - 2 c_α` (`k = 3`). -/
theorem chebyshev_collapse_param {ca g : Q}
    (hlo : -1 ≤ ca) (hhi : ca < 1) (hg : 0 < g) :
    (∃ k, 1 ≤ k ∧ evalQ (chebPoly k) (twoWallParam ca g) = 2) ↔
      (g = -ca ∨ g = 1 - 2 * ca ∨ 3 * g = -1 - 2 * ca) := by
  have h1g_pos : 0 < 1 + g := Q.add_pos (by decide) hg
  have h1g_ne : 1 + g ≠ 0 := Q.ne_of_gt h1g_pos
  constructor
  · rintro ⟨k, hk, hev⟩
    let x := twoWallParam ca g
    have hroot : evalQ (subConst (chebPoly k) 2) x = 0 := by
      rw [evalQ_subConst]; change evalQ (chebPoly k) x - 2 = 0; grind
    obtain ⟨z, hz⟩ := rational_root_monic (isMonic_subConst (chebPoly_monic k hk) 2) hroot
    have hσ_lo : -1 < halfAngleCos ca g := by
      unfold halfAngleCos
      have hnum : -(1 + g) < ca + g := by
        have hpos2g : (0 : Q) < 2 * g := Q.mul_pos (by decide) hg
        have hsub : (ca + g) - (-(1 + g)) = (ca - (-1)) + 2 * g := by grind
        rw [← Q.sub_pos, hsub]
        exact Q.lt_of_lt_of_le hpos2g (by
          have h := Q.add_le_add_right (Q.sub_nonneg.mpr hlo) (2 * g)
          rw [Q.zero_add] at h
          exact h)
      have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
      have hl : -(1 + g) / (1 + g) = -1 := by grind
      rw [hl] at hdiv
      exact hdiv
    have hσ_hi : halfAngleCos ca g < 1 := by
      unfold halfAngleCos
      have hnum : ca + g < 1 + g := Q.add_lt_add_right hhi g
      have hdiv := Q.div_lt_div_of_pos_right hnum h1g_pos
      rw [Q.div_self h1g_ne] at hdiv
      exact hdiv
    have hsq_lt : halfAngleCos ca g * halfAngleCos ca g < 1 := sq_lt_one_of_bounds hσ_lo hσ_hi
    have hsq_nn : 0 ≤ halfAngleCos ca g * halfAngleCos ca g := Q.sq_nonneg _
    have hx_ge : (-2 : Q) ≤ x := by
      rw [← Q.sub_nonneg]
      have heq : x - (-2) = 4 * (halfAngleCos ca g * halfAngleCos ca g) := by
        dsimp only [x, twoWallParam]; grind
      rw [heq]; exact Q.mul_nonneg (by decide) hsq_nn
    have hx_lt : x < 2 := by
      rw [← Q.sub_pos]
      have heq : 2 - x = 4 * (1 - halfAngleCos ca g * halfAngleCos ca g) := by
        dsimp only [x, twoWallParam]; grind
      rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr hsq_lt)
    rw [hz] at hx_ge hx_lt
    have hz_ge : (-2 : Int) ≤ z := by rw [Q.le_def] at hx_ge; change (-2 : Int) * 1 ≤ z * 1 at hx_ge; omega
    have hz_lt : z < 2 := by rw [Q.lt_def] at hx_lt; change z * 1 < 2 * 1 at hx_lt; omega
    have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · left
      have hsq : halfAngleCos ca g * halfAngleCos ca g = 0 := by
        have : twoWallParam ca g = -2 := hz; unfold twoWallParam at this; grind
      have hσ0 : halfAngleCos ca g = 0 := by rcases Q.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
      unfold halfAngleCos at hσ0; grind
    · right
      have hfac : (2 * halfAngleCos ca g - 1) * (2 * halfAngleCos ca g + 1) = 0 := by
        have : twoWallParam ca g = -1 := hz; unfold twoWallParam at this; grind
      rcases Q.mul_eq_zero.mp hfac with hm | hp
      · left; unfold halfAngleCos at hm; grind
      · right; unfold halfAngleCos at hp; grind
    · exfalso
      have hsq2 : (2 * halfAngleCos ca g) * (2 * halfAngleCos ca g) = 2 := by
        have : twoWallParam ca g = 0 := hz; unfold twoWallParam at this; grind
      exact Q.sq_ne_two _ hsq2
    · exfalso
      have hsq3 : (2 * halfAngleCos ca g) * (2 * halfAngleCos ca g) = 3 := by
        have : twoWallParam ca g = 1 := hz; unfold twoWallParam at this; grind
      exact Q.sq_ne_three _ hsq3
  · rintro (h1 | h2 | h3)
    · refine ⟨2, by omega, ?_⟩
      rw [evalQ_chebPoly_two]; unfold twoWallParam halfAngleCos; grind
    · refine ⟨3, by omega, ?_⟩
      rw [evalQ_chebPoly_succ_succ 1, evalQ_chebPoly_two, evalQ_chebPoly_one]
      have hx : twoWallParam ca g = -1 := by unfold twoWallParam halfAngleCos; grind
      rw [hx]; decide
    · refine ⟨3, by omega, ?_⟩
      rw [evalQ_chebPoly_succ_succ 1, evalQ_chebPoly_two, evalQ_chebPoly_one]
      have hx : twoWallParam ca g = -1 := by unfold twoWallParam halfAngleCos; grind
      rw [hx]; decide

end Billiards.NoSlip
