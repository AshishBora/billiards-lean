/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.NoSlip.Rat

/-!
# Part VI, Module 2: Exact 52-State SFT, $D_4$ Quotient, Collatz–Wielandt & Primitivity (`Billiards/Horseshoe/SymbolicShift.lean`)

Formalizes **Theorem 3 (Exact Topological Entropy $h_{\text{top}} \ge \ln\lambda_{\text{PF}} > 0.6403$
& Exponential Periodic Orbit Growth)** for the 12-symbol, 52-state pruned subshift of finite type
$\Sigma_A$ on $E_2(1)$ with zero external dependencies and zero `native_decide`:
1. **12-Symbol Dyadic Alphabet & 52-State Transition Matrix (`A52`):**
   Four $D_4$ caps (`Fin 4`) $\times$ three sub-arcs (`L | C | R`), 13 canonical directed edge types
   (`Fin 13`), and the exact $52 \times 52$ transition matrix `A52` on `Fin 52` (`4 × 13`).
2. **Exact $4 \times 4$ $D_4$-Lumped Quotient (`M4` & `A52_lumps_to_M4`):**
   Exact row-lumping onto `M4` with Cayley–Hamilton identity `M4^4 - 2 M4^3 + M4^2 - M4 - I = 0`
   (`M4_charpoly`) and rational root isolation `1897/1000 < λ_PF < 1898/1000`.
3. **Pure-`Nat` Collatz–Wielandt Exponential Lower Bound (`collatz_wielandt_lower_bound`):**
   Using the 4-integer vector `v = (1897, 1702, 2229, 1000)`, proves by elementary induction on `n`
   that `1897^n * v_i ≤ 1000^n * (M4^n v)_i` and `1897^n * 52000 ≤ 1000^n * 2229 * totalWords52 n`.
4. **Primitivity $A^{9} > 0$, Exact Low-Period Traces & Universal Periodic-Orbit Growth
   (`SFT_primitivity_and_traces`):**
   Uses exact $D_4$ block-circulant propagation (`blockPow`, proved equivalent to `matPow52`) to
   kernel-verify `∀ i j : Fin 52, 1 ≤ matPow52 A52 9 i j`, exact traces `tr(A^2) = 4`,
   `tr(A^3) = 24`, `tr(A^4) = 12`, `tr(A^5) = 40`, `tr(A^6) = 76`, `tr(A^7) = 112`,
   `tr(A^8) = 204`, `tr(A^9) = 384`, and the universal bound
   `∀ n ≥ 9, 1000 * 1897^(n - 9) ≤ 2229 * 1000^(n - 9) * trace52 (matPow52 A52 n)`.
-/

namespace Billiards.Horseshoe

open Billiards.NoSlip

-- ============================================================================
-- 1. 12-Symbol Alphabet, 13 Canonical Edge Types & 52-State SFT Matrix A52
-- ============================================================================

/-- Three dyadic sub-arcs on each polar cap of $E_2(1)$. -/
inductive SubArc where
  | L : SubArc
  | C : SubArc
  | R : SubArc
  deriving DecidableEq, Repr

/-- The 12-symbol alphabet: 4 polar caps × 3 sub-arcs. -/
abbrev Symbol := Fin 4 × SubArc

/-- Relative incoming cap offset `(i - j) mod 4 ∈ {1, 2, 3}` for each of the 13 canonical edge types. -/
def edgeRel : Fin 13 → Nat
  | ⟨0, _⟩  => 1  -- (1, C, C)
  | ⟨1, _⟩  => 1  -- (1, C, L)
  | ⟨2, _⟩  => 1  -- (1, R, C)
  | ⟨3, _⟩  => 2  -- (2, C, C)
  | ⟨4, _⟩  => 2  -- (2, C, L)
  | ⟨5, _⟩  => 2  -- (2, C, R)
  | ⟨6, _⟩  => 2  -- (2, L, C)
  | ⟨7, _⟩  => 2  -- (2, L, R)
  | ⟨8, _⟩  => 2  -- (2, R, C)
  | ⟨9, _⟩  => 2  -- (2, R, L)
  | ⟨10, _⟩ => 3  -- (3, C, C)
  | ⟨11, _⟩ => 3  -- (3, C, R)
  | ⟨12, _⟩ => 3  -- (3, L, C)

/-- Incoming and outgoing sub-arc `(σ_in, σ_out)` for each of the 13 canonical edge types. -/
def edgeArcs : Fin 13 → SubArc × SubArc
  | ⟨0, _⟩  => (.C, .C)
  | ⟨1, _⟩  => (.C, .L)
  | ⟨2, _⟩  => (.R, .C)
  | ⟨3, _⟩  => (.C, .C)
  | ⟨4, _⟩  => (.C, .L)
  | ⟨5, _⟩  => (.C, .R)
  | ⟨6, _⟩  => (.L, .C)
  | ⟨7, _⟩  => (.L, .R)
  | ⟨8, _⟩  => (.R, .C)
  | ⟨9, _⟩  => (.R, .L)
  | ⟨10, _⟩ => (.C, .C)
  | ⟨11, _⟩ => (.C, .R)
  | ⟨12, _⟩ => (.L, .C)

/-- Exact list of admissible outgoing edge types (25 canonical transitions total) from each edge type. -/
def edgeOuts : Fin 13 → List (Fin 13)
  | ⟨0, _⟩  => [⟨0, by decide⟩, ⟨1, by decide⟩]
  | ⟨1, _⟩  => [⟨6, by decide⟩, ⟨7, by decide⟩]
  | ⟨2, _⟩  => [⟨0, by decide⟩, ⟨1, by decide⟩]
  | ⟨3, _⟩  => [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
  | ⟨4, _⟩  => [⟨12, by decide⟩]
  | ⟨5, _⟩  => [⟨2, by decide⟩]
  | ⟨6, _⟩  => [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
  | ⟨7, _⟩  => [⟨2, by decide⟩]
  | ⟨8, _⟩  => [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]
  | ⟨9, _⟩  => [⟨12, by decide⟩]
  | ⟨10, _⟩ => [⟨10, by decide⟩, ⟨11, by decide⟩]
  | ⟨11, _⟩ => [⟨8, by decide⟩, ⟨9, by decide⟩]
  | ⟨12, _⟩ => [⟨10, by decide⟩, ⟨11, by decide⟩]

/-- Next cap after following outgoing edge type `e2` from arriving cap `c`. -/
def nextCap (c : Fin 4) (e2 : Fin 13) : Fin 4 :=
  ⟨(c.val + 4 - edgeRel e2) % 4, Nat.mod_lt _ (by decide)⟩

/-- Encode `(c, e) : Fin 4 × Fin 13` as a state in `Fin 52`. -/
def stateOf (c : Fin 4) (e : Fin 13) : Fin 52 :=
  ⟨c.val * 13 + e.val, by omega⟩

/-- Extract arriving cap `c : Fin 4` from a state `s : Fin 52`. -/
def capOf (s : Fin 52) : Fin 4 :=
  ⟨s.val / 13, by omega⟩

/-- Extract canonical edge type `e : Fin 13` from a state `s : Fin 52`. -/
def edgeOf (s : Fin 52) : Fin 13 :=
  ⟨s.val % 13, Nat.mod_lt _ (by decide)⟩

/-- Exact $52 \times 52$ transition matrix `A52` of the pruned horseshoe SFT $\Sigma_A$. -/
def A52 (i j : Fin 52) : Nat :=
  let c1 := capOf i
  let e1 := edgeOf i
  let c2 := capOf j
  let e2 := edgeOf j
  if e2 ∈ edgeOuts e1 ∧ c2 = nextCap c1 e2 then 1 else 0

-- ============================================================================
-- 2. Finite Sums & Matrix Algebra on Fin 4 and Fin 52
-- ============================================================================

/-- Sum of `f` over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  unfold finSum
  have hl : ∀ (l : List (Fin n)) (init : Nat),
      l.foldl (fun acc i => acc + f i) init = l.foldl (fun acc i => acc + g i) init := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, h a]; exact ih _
  exact hl _ 0

theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  unfold finSum
  have hl : ∀ (l : List (Fin n)) (a b : Nat), a ≤ b →
      l.foldl (fun acc i => acc + f i) a ≤ l.foldl (fun acc i => acc + g i) b := by
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons x t ih =>
      intro a b hab
      simp only [List.foldl_cons]
      exact ih _ _ (Nat.add_le_add hab (h x))
  exact hl _ 0 0 (Nat.le_refl 0)

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    c * finSum f = finSum (fun i => c * f i) := by
  unfold finSum
  have hl : ∀ (l : List (Fin n)) (init : Nat),
      c * l.foldl (fun acc i => acc + f i) init =
      l.foldl (fun acc i => acc + c * f i) (c * init) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (init + f x), Nat.mul_add]
  simpa using hl (List.finRange n) 0

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  have hl : ∀ (l : List (Fin n)) (a b : Nat),
      l.foldl (fun acc i => acc + (f i + g i)) (a + b) =
      l.foldl (fun acc i => acc + f i) a + l.foldl (fun acc i => acc + g i) b := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x t ih =>
      intro a b
      simp only [List.foldl_cons]
      have h1 : a + b + (f x + g x) = (a + f x) + (b + g x) := by omega
      rw [h1]; exact ih (a + f x) (b + g x)
  simpa using hl (List.finRange n) 0 0

theorem finSum_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  unfold finSum
  have hl : ∀ (l : List (Fin n)) (acc : Fin m → Nat),
      l.foldl (fun s i => s + (List.finRange m).foldl (fun a j => a + f i j) 0)
        ((List.finRange m).foldl (fun a j => a + acc j) 0) =
      (List.finRange m).foldl (fun a j => a + l.foldl (fun s i => s + f i j) (acc j)) 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x t ih =>
      intro acc
      simp only [List.foldl_cons]
      have hadd :
          (List.finRange m).foldl (fun a j => a + acc j) 0 +
          (List.finRange m).foldl (fun a j => a + f x j) 0 =
          (List.finRange m).foldl (fun a j => a + (acc j + f x j)) 0 :=
        (finSum_add acc (f x)).symm
      rw [hadd]
      exact ih (fun j => acc j + f x j)
  have h0 : (List.finRange m).foldl (fun a (_ : Fin m) => a + 0) 0 = 0 := by
    have hz : ∀ (l : List (Fin m)) (k : Nat), l.foldl (fun a _ => a + 0) k = k := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons _ _ ih => intro k; simp only [List.foldl_cons, Nat.add_zero]; exact ih k
    exact hz _ 0
  have hres := hl (List.finRange n) (fun _ => 0)
  rw [h0] at hres
  exact hres

private theorem mem_finRange {n : Nat} (k : Fin n) : k ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  exact ⟨k.val, by simp, by simp⟩

private theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij h
  have hval := congrArg Fin.val h
  simp at hval
  omega

theorem finSum_le_of_mem {n : Nat} (f : Fin n → Nat) (k : Fin n) : f k ≤ finSum f := by
  unfold finSum
  have hmem : k ∈ List.finRange n := mem_finRange k
  have hl : ∀ (l : List (Fin n)) (init : Nat),
      (k ∈ l → f k ≤ l.foldl (fun acc i => acc + f i) init) ∧
      init ≤ l.foldl (fun acc i => acc + f i) init := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨fun h => absurd h (List.not_mem_nil), Nat.le_refl init⟩
    | cons x t ih =>
      intro init
      simp only [List.foldl_cons]
      have h1 := ih (init + f x)
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | ht
        · exact Nat.le_trans (Nat.le_add_left (f k) init) h1.2
        · exact h1.1 ht
      · exact Nat.le_trans (Nat.le_add_right init (f x)) h1.2
  exact (hl (List.finRange n) 0).1 hmem

/-- Matrix-vector product `(M * v)_i`. -/
def matVec {n : Nat} (M : Fin n → Fin n → Nat) (v : Fin n → Nat) (i : Fin n) : Nat :=
  finSum (fun j => M i j * v j)

/-- Matrix product `(M * N)_{i,j}`. -/
def matMul {n : Nat} (M N : Fin n → Fin n → Nat) (i j : Fin n) : Nat :=
  finSum (fun k => M i k * N k j)

/-- Matrix power `M^p`. -/
def matPow {n : Nat} (M : Fin n → Fin n → Nat) : Nat → Fin n → Fin n → Nat
  | 0 => fun i j => if i = j then 1 else 0
  | p + 1 => matMul M (matPow M p)

/-- Matrix trace `∑_i M_{i,i}`. -/
def matTrace {n : Nat} (M : Fin n → Fin n → Nat) : Nat :=
  finSum (fun i => M i i)

theorem matMul_vec {n : Nat} (M N : Fin n → Fin n → Nat) (v : Fin n → Nat) (i : Fin n) :
    matVec (matMul M N) v i = matVec M (matVec N v) i := by
  unfold matVec matMul
  calc finSum (fun j => finSum (fun k => M i k * N k j) * v j)
      = finSum (fun j => finSum (fun k => (M i k * N k j) * v j)) := by
        apply finSum_congr; intro j
        rw [Nat.mul_comm, finSum_mul_left]
        apply finSum_congr; intro k; rw [Nat.mul_comm]
    _ = finSum (fun k => finSum (fun j => (M i k * N k j) * v j)) := finSum_swap _
    _ = finSum (fun k => M i k * finSum (fun j => N k j * v j)) := by
        apply finSum_congr; intro k
        rw [finSum_mul_left]
        apply finSum_congr; intro j; exact Nat.mul_assoc _ _ _

theorem matPow_zero_vec {n : Nat} (M : Fin n → Fin n → Nat) (v : Fin n → Nat) (i : Fin n) :
    matVec (matPow M 0) v i = v i := by
  unfold matVec matPow finSum
  have hl : ∀ (l : List (Fin n)) (init : Nat),
      l.Nodup →
      l.foldl (fun acc j => acc + (if i = j then 1 else 0) * v j) init =
      if i ∈ l then init + v i else init := by
    intro l
    induction l with
    | nil => intro init _; simp
    | cons x t ih =>
      intro init hnd
      rcases List.nodup_cons.mp hnd with ⟨hx, hnd_t⟩
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hix : i = x
      · subst hix
        rw [if_pos rfl, Nat.one_mul, ih (init + v i) hnd_t, if_neg hx, if_pos (Or.inl rfl)]
      · rw [if_neg hix, Nat.zero_mul, Nat.add_zero, ih init hnd_t]
        by_cases hit : i ∈ t
        · rw [if_pos hit, if_pos (Or.inr hit)]
        · rw [if_neg hit, if_neg (by intro h; rcases h with rfl | ht; exact hix rfl; exact hit ht)]
  have hres := hl (List.finRange n) 0 (nodup_finRange n)
  rw [if_pos (mem_finRange i), Nat.zero_add] at hres
  exact hres

theorem matPow_add {n : Nat} (M : Fin n → Fin n → Nat) (a b : Nat) (i j : Fin n) :
    matPow M (a + b) i j = matMul (matPow M a) (matPow M b) i j := by
  induction a generalizing i with
  | zero =>
    rw [Nat.zero_add]
    change matPow M b i j = matVec (matPow M 0) (fun k => matPow M b k j) i
    rw [matPow_zero_vec]
  | succ a ih =>
    rw [Nat.succ_add]
    change matMul M (matPow M (a + b)) i j = matMul (matMul M (matPow M a)) (matPow M b) i j
    have h1 : matMul M (matPow M (a + b)) i j =
        matVec M (matVec (matPow M a) (fun k => matPow M b k j)) i := by
      unfold matMul matVec
      apply finSum_congr; intro k
      rw [ih k]
      rfl
    rw [h1, ← matMul_vec]
    rfl

-- ============================================================================
-- 3. Exact 4×4 D₄-Lumped Matrix M4, Characteristic Polynomial & Root Isolation
-- ============================================================================

/-- Exact $4 \times 4$ $D_4$-lumped transition matrix `M4` of $\Sigma_A$. -/
def M4 : Fin 4 → Fin 4 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, _ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 1 | ⟨1, _⟩, ⟨3, _⟩ => 1 | ⟨1, _⟩, _ => 0
  | ⟨2, _⟩, ⟨2, _⟩ => 1 | ⟨2, _⟩, ⟨3, _⟩ => 2 | ⟨2, _⟩, _ => 0
  | ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨3, _⟩, _ => 0

/-- Exact lumping class map `Fin 13 → Fin 4`:
`a = {0,2,10,12}`, `b = {1,11}`, `c = {3,6,8}`, `d = {4,5,7,9}`. -/
def edgeClass : Fin 13 → Fin 4
  | ⟨0, _⟩  => ⟨0, by decide⟩
  | ⟨1, _⟩  => ⟨1, by decide⟩
  | ⟨2, _⟩  => ⟨0, by decide⟩
  | ⟨3, _⟩  => ⟨2, by decide⟩
  | ⟨4, _⟩  => ⟨3, by decide⟩
  | ⟨5, _⟩  => ⟨3, by decide⟩
  | ⟨6, _⟩  => ⟨2, by decide⟩
  | ⟨7, _⟩  => ⟨3, by decide⟩
  | ⟨8, _⟩  => ⟨2, by decide⟩
  | ⟨9, _⟩  => ⟨3, by decide⟩
  | ⟨10, _⟩ => ⟨0, by decide⟩
  | ⟨11, _⟩ => ⟨1, by decide⟩
  | ⟨12, _⟩ => ⟨0, by decide⟩

/-- Lumping class of any state `s : Fin 52`. -/
def lumpClass (s : Fin 52) : Fin 4 := edgeClass (edgeOf s)

/-- Characteristic polynomial $p(\lambda) = \lambda^4 - 2\lambda^3 + \lambda^2 - \lambda - 1$ of `M4`. -/
def charPoly4 (x : Q) : Q :=
  x * x * x * x - 2 * (x * x * x) + x * x - x - 1

/-- **Theorem 3(a) (Exact Cayley–Hamilton Identity & Perron–Frobenius Root Isolation on `M4`):**
1. Exact matrix Cayley–Hamilton identity: `M4^4 + M4^2 = 2 * M4^3 + M4 + I_4` (i.e. `M4^4 - 2 M4^3 + M4^2 - M4 - I = 0`).
2. Strict rational root isolation of $\lambda_{\text{PF}}$:
   `charPoly4 (1897 / 1000) < 0 ∧ 0 < charPoly4 (1898 / 1000)`. -/
theorem M4_charpoly :
    (∀ i j : Fin 4,
      matPow M4 4 i j + matPow M4 2 i j =
        2 * matPow M4 3 i j + M4 i j + (if i = j then 1 else 0)) ∧
    (charPoly4 (1897 / 1000) < 0 ∧ 0 < charPoly4 (1898 / 1000)) := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Exact $D_4$ Row-Lumping Theorem (`A52_lumps_to_M4`):**
For every state `i : Fin 52` and class function `f : Fin 4 → Nat`,
`(A52 * (f ∘ lumpClass))_i = (M4 * f)_{lumpClass i}`. -/
theorem A52_lumps_to_M4 (f : Fin 4 → Nat) (i : Fin 52) :
    matVec A52 (fun j => f (lumpClass j)) i = matVec M4 f (lumpClass i) := by
  -- Express both sides as linear combinations of f 0, f 1, f 2, f 3!
  have hbase : ∀ (k : Fin 4),
      finSum (fun j : Fin 52 => if lumpClass j = k then A52 i j else 0) = M4 (lumpClass i) k := by
    revert i; decide
  have hsplit : ∀ (j : Fin 52),
      A52 i j * f (lumpClass j) =
      finSum (fun k : Fin 4 => (if lumpClass j = k then A52 i j else 0) * f k) := by
    intro j
    have hlc : ∀ (c : Fin 4),
        A52 i j * f c =
        (if c = ⟨0, by decide⟩ then A52 i j else 0) * f ⟨0, by decide⟩ +
        (if c = ⟨1, by decide⟩ then A52 i j else 0) * f ⟨1, by decide⟩ +
        (if c = ⟨2, by decide⟩ then A52 i j else 0) * f ⟨2, by decide⟩ +
        (if c = ⟨3, by decide⟩ then A52 i j else 0) * f ⟨3, by decide⟩ := by
      rintro ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
      | 3, _ => simp
    change A52 i j * f (lumpClass j) =
      0 + (if lumpClass j = ⟨0, by decide⟩ then A52 i j else 0) * f ⟨0, by decide⟩ +
      (if lumpClass j = ⟨1, by decide⟩ then A52 i j else 0) * f ⟨1, by decide⟩ +
      (if lumpClass j = ⟨2, by decide⟩ then A52 i j else 0) * f ⟨2, by decide⟩ +
      (if lumpClass j = ⟨3, by decide⟩ then A52 i j else 0) * f ⟨3, by decide⟩
    rw [Nat.zero_add]
    exact hlc (lumpClass j)
  unfold matVec
  calc finSum (fun j : Fin 52 => A52 i j * f (lumpClass j))
      = finSum (fun j : Fin 52 =>
          finSum (fun k : Fin 4 => (if lumpClass j = k then A52 i j else 0) * f k)) :=
        finSum_congr hsplit
    _ = finSum (fun k : Fin 4 =>
          finSum (fun j : Fin 52 => (if lumpClass j = k then A52 i j else 0) * f k)) :=
        finSum_swap _
    _ = finSum (fun k : Fin 4 => M4 (lumpClass i) k * f k) := by
        apply finSum_congr; intro k
        rw [← hbase k, Nat.mul_comm, finSum_mul_left]
        apply finSum_congr; intro j; rw [Nat.mul_comm]

-- ============================================================================
-- 4. Pure-Nat Collatz–Wielandt Certificate & Word-Count Exponential Growth
-- ============================================================================

/-- Explicit 4-integer Collatz–Wielandt sub-eigenvector `v = (1897, 1702, 2229, 1000)`. -/
def vCW : Fin 4 → Nat
  | ⟨0, _⟩ => 1897
  | ⟨1, _⟩ => 1702
  | ⟨2, _⟩ => 2229
  | ⟨3, _⟩ => 1000

/-- Lifted 52-state Collatz–Wielandt vector `vCW52 i = vCW (lumpClass i)`. -/
def vCW52 (i : Fin 52) : Nat := vCW (lumpClass i)

/-- Total number of admissible length-`n` transitions (sum of all entries of `A52^n`). -/
def totalWords52 (n : Nat) : Nat :=
  finSum (fun i : Fin 52 => finSum (fun j : Fin 52 => matPow A52 n i j))

theorem vCW_step : ∀ i : Fin 4, 1897 * vCW i ≤ 1000 * matVec M4 vCW i := by decide

theorem vCW52_bounds (i : Fin 52) : 1000 ≤ vCW52 i ∧ vCW52 i ≤ 2229 := by
  revert i; decide

/-- **Theorem 3(b) (Pure-`Nat` Collatz–Wielandt Exponential Lower Bound):**
1. On `M4`: `∀ n i, 1897^n * vCW i ≤ 1000^n * (M4^n * vCW)_i`.
2. Lifted to `A52`: `∀ n i, 1897^n * vCW52 i ≤ 1000^n * (A52^n * vCW52)_i`.
3. Universal word-count growth: `∀ n, 1897^n * (1000 * 52) ≤ 1000^n * (2229 * totalWords52 n)`. -/
theorem collatz_wielandt_lower_bound :
    (∀ (n : Nat) (i : Fin 4), 1897 ^ n * vCW i ≤ 1000 ^ n * matVec (matPow M4 n) vCW i) ∧
    (∀ (n : Nat) (i : Fin 52), 1897 ^ n * vCW52 i ≤ 1000 ^ n * matVec (matPow A52 n) vCW52 i) ∧
    (∀ (n : Nat), 1897 ^ n * (1000 * 52) ≤ 1000 ^ n * (2229 * totalWords52 n)) := by
  have hM4 : ∀ (n : Nat) (i : Fin 4),
      1897 ^ n * vCW i ≤ 1000 ^ n * matVec (matPow M4 n) vCW i := by
    intro n
    induction n with
    | zero =>
      intro i; simp only [Nat.pow_zero, Nat.one_mul, matPow_zero_vec]; exact Nat.le_refl _
    | succ n ih =>
      intro i
      change 1897 ^ (n + 1) * vCW i ≤ 1000 ^ (n + 1) * matVec (matMul M4 (matPow M4 n)) vCW i
      rw [matMul_vec, Nat.pow_succ, Nat.pow_succ]
      have h1 : 1897 ^ n * (1897 * vCW i) ≤ 1897 ^ n * (1000 * matVec M4 vCW i) :=
        Nat.mul_le_mul_left _ (vCW_step i)
      have h2 : 1897 ^ n * matVec M4 vCW i ≤
          1000 ^ n * matVec M4 (matVec (matPow M4 n) vCW) i := by
        unfold matVec
        rw [finSum_mul_left, finSum_mul_left]
        apply finSum_le; intro j
        calc 1897 ^ n * (M4 i j * vCW j)
            = M4 i j * (1897 ^ n * vCW j) := by rw [← Nat.mul_assoc, Nat.mul_comm (1897 ^ n), Nat.mul_assoc]
          _ ≤ M4 i j * (1000 ^ n * matVec (matPow M4 n) vCW j) := Nat.mul_le_mul_left _ (ih j)
          _ = 1000 ^ n * (M4 i j * matVec (matPow M4 n) vCW j) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (M4 i j), Nat.mul_assoc]
      have h3 : 1000 * (1897 ^ n * matVec M4 vCW i) ≤
          1000 * (1000 ^ n * matVec M4 (matVec (matPow M4 n) vCW) i) :=
        Nat.mul_le_mul_left 1000 h2
      calc 1897 ^ n * 1897 * vCW i
          = 1897 ^ n * (1897 * vCW i) := Nat.mul_assoc _ _ _
        _ ≤ 1897 ^ n * (1000 * matVec M4 vCW i) := h1
        _ = 1000 * (1897 ^ n * matVec M4 vCW i) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (1897 ^ n) 1000, Nat.mul_assoc]
        _ ≤ 1000 * (1000 ^ n * matVec M4 (matVec (matPow M4 n) vCW) i) := h3
        _ = 1000 ^ n * 1000 * matVec M4 (matVec (matPow M4 n) vCW) i := by
              rw [← Nat.mul_assoc, Nat.mul_comm 1000 (1000 ^ n)]
  have hA52_eq : ∀ (n : Nat) (i : Fin 52),
      matVec (matPow A52 n) vCW52 i = matVec (matPow M4 n) vCW (lumpClass i) := by
    intro n
    induction n with
    | zero =>
      intro i; rw [matPow_zero_vec, matPow_zero_vec]; rfl
    | succ n ih =>
      intro i
      change matVec (matMul A52 (matPow A52 n)) vCW52 i =
        matVec (matMul M4 (matPow M4 n)) vCW (lumpClass i)
      rw [matMul_vec, matMul_vec]
      have hcongr : matVec A52 (matVec (matPow A52 n) vCW52) i =
          matVec A52 (fun j => matVec (matPow M4 n) vCW (lumpClass j)) i := by
        unfold matVec; apply finSum_congr; intro j
        change A52 i j * matVec (matPow A52 n) vCW52 j =
          A52 i j * matVec (matPow M4 n) vCW (lumpClass j)
        rw [ih j]
      rw [hcongr, A52_lumps_to_M4]
  have hA52 : ∀ (n : Nat) (i : Fin 52),
      1897 ^ n * vCW52 i ≤ 1000 ^ n * matVec (matPow A52 n) vCW52 i := by
    intro n i; rw [hA52_eq n i]; exact hM4 n (lumpClass i)
  have hTot : ∀ (n : Nat), 1897 ^ n * (1000 * 52) ≤ 1000 ^ n * (2229 * totalWords52 n) := by
    intro n
    have hsum1 : finSum (fun _ : Fin 52 => 1000) = 1000 * 52 := by decide
    have hlow : 1897 ^ n * (1000 * 52) ≤ 1000 ^ n * finSum (fun i : Fin 52 => matVec (matPow A52 n) vCW52 i) := by
      rw [← hsum1, finSum_mul_left, finSum_mul_left]
      apply finSum_le; intro i
      exact Nat.le_trans (Nat.mul_le_mul_left _ (vCW52_bounds i).1) (hA52 n i)
    have hup : finSum (fun i : Fin 52 => matVec (matPow A52 n) vCW52 i) ≤ 2229 * totalWords52 n := by
      unfold totalWords52 matVec
      rw [finSum_mul_left]
      apply finSum_le; intro i
      rw [finSum_mul_left]
      apply finSum_le; intro j
      rw [Nat.mul_comm 2229]
      exact Nat.mul_le_mul_left _ (vCW52_bounds j).2
    exact Nat.le_trans hlow (Nat.mul_le_mul_left _ hup)
  exact ⟨hM4, hA52, hTot⟩

-- ============================================================================
-- 5. Fast Exact D₄ Block-Circulant Matrix Power (Primitivity A^9 > 0 & Traces)
-- ============================================================================

/-- 3D nested list `4 × 13 × 13` storing a $D_4$ block-circulant matrix (max list depth 13). -/
abbrev BlockMat := List (List (List Nat))

/-- Safe lookup `B[dc][e1][e2]`. -/
def blockGet (B : BlockMat) (dc e1 e2 : Nat) : Nat :=
  ((B.getD dc []).getD e1 []).getD e2 0

/-- Identity $D_4$ block-circulant matrix (`dc = 0` and `e1 = e2`). -/
def blockId : BlockMat :=
  (List.finRange 4).map fun dc =>
    (List.finRange 13).map fun e1 =>
      (List.finRange 13).map fun e2 =>
        if dc.val = 0 ∧ e1.val = e2.val then 1 else 0

/-- Left-multiplication of a $D_4$ block-circulant matrix `B` by `A52`. -/
def blockStep (B : BlockMat) : BlockMat :=
  (List.finRange 4).map fun dc =>
    (List.finRange 13).map fun e1 =>
      (List.finRange 13).map fun e2 =>
        (edgeOuts e1).foldl (fun acc eMid =>
          let dc' := (dc.val + edgeRel eMid) % 4
          acc + blockGet B dc' eMid.val e2.val) 0

/-- `n`-th power of `A52` stored in $D_4$ block-circulant form (`4 × 13 × 13`). -/
def blockPow : Nat → BlockMat
  | 0 => blockId
  | n + 1 => blockStep (blockPow n)

/-- Lookup `(matPow A52 n) i j` in `blockPow n`. -/
def blockLookup (B : BlockMat) (i j : Fin 52) : Nat :=
  let dc := ((capOf j).val + 4 - (capOf i).val) % 4
  blockGet B dc (edgeOf i).val (edgeOf j).val

private theorem getD_map_finRange {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    ((List.finRange n).map f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem A52_row_sum (i : Fin 52) (g : Fin 52 → Nat) :
    finSum (fun k : Fin 52 => A52 i k * g k) =
    (edgeOuts (edgeOf i)).foldl (fun acc eMid => acc + g (stateOf (nextCap (capOf i) eMid) eMid)) 0 := by
  have hcap_edge : ∀ (c : Fin 4) (e : Fin 13),
      capOf (stateOf c e) = c ∧ edgeOf (stateOf c e) = e := by
    intro c e; constructor
    · apply Fin.ext; unfold capOf stateOf; dsimp; omega
    · apply Fin.ext; unfold edgeOf stateOf; dsimp; omega
  have hstate_of : ∀ (k : Fin 52), stateOf (capOf k) (edgeOf k) = k := by
    intro k; apply Fin.ext; unfold stateOf capOf edgeOf; dsimp; omega
  let targets := (edgeOuts (edgeOf i)).map (fun eMid => stateOf (nextCap (capOf i) eMid) eMid)
  have hA_iff : ∀ (k : Fin 52), A52 i k = if k ∈ targets then 1 else 0 := by
    intro k
    unfold A52 targets
    by_cases h : edgeOf k ∈ edgeOuts (edgeOf i) ∧ capOf k = nextCap (capOf i) (edgeOf k)
    · rw [if_pos h]
      have hm : k ∈ (edgeOuts (edgeOf i)).map (fun eMid => stateOf (nextCap (capOf i) eMid) eMid) := by
        apply List.mem_map.mpr
        refine ⟨edgeOf k, h.1, ?_⟩
        rw [← h.2, hstate_of k]
      rw [if_pos hm]
    · rw [if_neg h]
      have hnm : k ∉ (edgeOuts (edgeOf i)).map (fun eMid => stateOf (nextCap (capOf i) eMid) eMid) := by
        intro hm
        rcases List.mem_map.mp hm with ⟨eMid, heMid, hkeq⟩
        have hc := (hcap_edge (nextCap (capOf i) eMid) eMid).1
        have he := (hcap_edge (nextCap (capOf i) eMid) eMid).2
        rw [hkeq] at hc he
        exact h ⟨he ▸ heMid, hc.trans (by rw [he])⟩
      rw [if_neg hnm]
  have hnd_t : targets.Nodup := by
    change ((edgeOuts (edgeOf i)).map (fun eMid => stateOf (nextCap (capOf i) eMid) eMid)).Nodup
    revert i; decide
  have hfold_map :
      (edgeOuts (edgeOf i)).foldl (fun acc eMid => acc + g (stateOf (nextCap (capOf i) eMid) eMid)) 0 =
      targets.foldl (fun acc k => acc + g k) 0 := by
    unfold targets
    rw [List.foldl_map]
  rw [hfold_map]
  have hcongr : finSum (fun k : Fin 52 => A52 i k * g k) =
      finSum (fun k : Fin 52 => (if k ∈ targets then 1 else 0) * g k) :=
    finSum_congr (fun k => by rw [hA_iff k])
  rw [hcongr]
  have hgen : ∀ (t : List (Fin 52)), t.Nodup →
      finSum (fun k : Fin 52 => (if k ∈ t then 1 else 0) * g k) =
      t.foldl (fun acc k => acc + g k) 0 := by
    intro t
    induction t with
    | nil =>
      intro _
      simp only [List.not_mem_nil, ↓reduceIte, Nat.zero_mul, List.foldl_nil]
      unfold finSum
      have hz : ∀ (l : List (Fin 52)) (k : Nat), l.foldl (fun a _ => a + 0) k = k := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons _ _ ih => intro k; simp only [List.foldl_cons, Nat.add_zero]; exact ih k
      exact hz _ 0
    | cons x xs ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hx, hnd_xs⟩
      have hsplit_k : ∀ k : Fin 52,
          (if k ∈ x :: xs then 1 else 0) * g k =
          (if x = k then 1 else 0) * g k + (if k ∈ xs then 1 else 0) * g k := by
        intro k
        by_cases hkx : k = x
        · subst hkx; simp [hx]
        · have hne : x ≠ k := Ne.symm hkx; simp [hkx, hne]
      rw [finSum_congr hsplit_k, finSum_add, ih hnd_xs]
      have hsingle : finSum (fun k : Fin 52 => (if x = k then 1 else 0) * g k) = g x :=
        matPow_zero_vec A52 g x
      rw [hsingle]
      have hfold_shift : ∀ (l : List (Fin 52)) (a : Nat),
          l.foldl (fun acc k => acc + g k) a = a + l.foldl (fun acc k => acc + g k) 0 := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihy (a + g y), ihy (g y), Nat.add_assoc]
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hfold_shift xs (g x)]
  exact hgen targets hnd_t

private theorem edgeRel_le_three (e : Fin 13) : edgeRel e ≤ 3 := by
  revert e; decide

/-- Exact equivalence between `matPow A52 n` and the fast $D_4$ block-circulant matrix `blockPow n`. -/
theorem matPow_eq_blockLookup (n : Nat) (i j : Fin 52) :
    matPow A52 n i j = blockLookup (blockPow n) i j := by
  induction n generalizing i with
  | zero =>
    unfold matPow blockPow blockLookup blockGet blockId
    dsimp only
    have hdc : ((capOf j).val + 4 - (capOf i).val) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [getD_map_finRange _ _ _ hdc,
        getD_map_finRange _ _ _ (edgeOf i).isLt,
        getD_map_finRange _ _ _ (edgeOf j).isLt]
    dsimp only
    have hiff : i = j ↔ ((capOf j).val + 4 - (capOf i).val) % 4 = 0 ∧ (edgeOf i).val = (edgeOf j).val := by
      constructor
      · intro h; subst h; simp
      · rintro ⟨hc, he⟩
        unfold capOf at hc
        unfold edgeOf at he
        dsimp at hc he
        apply Fin.ext; omega
    by_cases h : i = j
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  | succ n ih =>
    change matMul A52 (matPow A52 n) i j = blockLookup (blockStep (blockPow n)) i j
    unfold matMul
    rw [A52_row_sum]
    unfold blockLookup blockGet blockStep
    dsimp only
    have hdc : ((capOf j).val + 4 - (capOf i).val) % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [getD_map_finRange _ _ _ hdc,
        getD_map_finRange _ _ _ (edgeOf i).isLt,
        getD_map_finRange _ _ _ (edgeOf j).isLt]
    dsimp only
    have he_eq : (⟨(edgeOf i).val, (edgeOf i).isLt⟩ : Fin 13) = edgeOf i := Fin.ext rfl
    rw [he_eq]
    have hfold : ∀ (l : List (Fin 13)) (acc : Nat),
        l.foldl (fun a eMid => a + matPow A52 n (stateOf (nextCap (capOf i) eMid) eMid) j) acc =
        l.foldl (fun a eMid =>
          a + blockGet (blockPow n) ((((capOf j).val + 4 - (capOf i).val) % 4 + edgeRel eMid) % 4)
            eMid.val (edgeOf j).val) acc := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons eMid t iht =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih (stateOf (nextCap (capOf i) eMid) eMid)]
        unfold blockLookup
        have hcap_s : (capOf (stateOf (nextCap (capOf i) eMid) eMid)).val =
            ((capOf i).val + 4 - edgeRel eMid) % 4 := by
          unfold capOf stateOf nextCap; dsimp; omega
        have hedge_s : (edgeOf (stateOf (nextCap (capOf i) eMid) eMid)).val = eMid.val := by
          unfold edgeOf stateOf; dsimp; omega
        have hdc_eq :
            ((capOf j).val + 4 - (capOf (stateOf (nextCap (capOf i) eMid) eMid)).val) % 4 =
            (((capOf j).val + 4 - (capOf i).val) % 4 + edgeRel eMid) % 4 := by
          rw [hcap_s]
          have hrel_le := edgeRel_le_three eMid
          have hi_lt := (capOf i).isLt
          have hj_lt := (capOf j).isLt
          omega
        rw [hdc_eq, hedge_s]
        exact iht _
    exact hfold (edgeOuts (edgeOf i)) 0

/-- Fast block trace formula: `4 * ∑_{e : Fin 13} B[0][e][e]`. -/
def blockTrace (n : Nat) : Nat :=
  let B := blockPow n
  4 * finSum (fun e : Fin 13 => blockGet B 0 e.val e.val)

theorem matTrace_eq_blockTrace (n : Nat) : matTrace (matPow A52 n) = blockTrace n := by
  unfold matTrace blockTrace
  have hdiag : ∀ i : Fin 52,
      matPow A52 n i i = blockGet (blockPow n) 0 (edgeOf i).val (edgeOf i).val := by
    intro i
    rw [matPow_eq_blockLookup n i i]
    unfold blockLookup
    dsimp only
    have h0 : ((capOf i).val + 4 - (capOf i).val) % 4 = 0 := by omega
    rw [h0]
  rw [finSum_congr hdiag]
  -- Sum over Fin 52 of f(edgeOf i) = 4 * sum over Fin 13 of f(e)
  have h4 : ∀ (f : Fin 13 → Nat),
      finSum (fun i : Fin 52 => f (edgeOf i)) = 4 * finSum f := by
    intro f
    have hbase : ∀ (k : Fin 13),
        finSum (fun i : Fin 52 => if edgeOf i = k then 1 else 0) = 4 := by
      decide
    have hsplit : ∀ (i : Fin 52),
        f (edgeOf i) = finSum (fun k : Fin 13 => (if edgeOf i = k then 1 else 0) * f k) := by
      intro i
      have h1 := (matPow_zero_vec (n := 13) (fun _ _ => 0) f (edgeOf i)).symm
      unfold matVec matPow at h1
      exact h1
    calc finSum (fun i : Fin 52 => f (edgeOf i))
        = finSum (fun i : Fin 52 =>
            finSum (fun k : Fin 13 => (if edgeOf i = k then 1 else 0) * f k)) :=
          finSum_congr hsplit
      _ = finSum (fun k : Fin 13 =>
            finSum (fun i : Fin 52 => (if edgeOf i = k then 1 else 0) * f k)) :=
          finSum_swap _
      _ = finSum (fun k : Fin 13 => 4 * f k) := by
          apply finSum_congr; intro k
          rw [← hbase k, Nat.mul_comm, finSum_mul_left]
          apply finSum_congr; intro i; rw [Nat.mul_comm]
      _ = 4 * finSum f := (finSum_mul_left 4 f).symm
  exact h4 (fun e => blockGet (blockPow n) 0 e.val e.val)

/-- Kernel-verified primitivity of `blockPow 9` (all 676 entries ≥ 1, zero `native_decide`!). -/
private theorem blockPow9_entry_pos (dc : Fin 4) (e1 e2 : Fin 13) :
    1 ≤ blockGet (blockPow 9) dc.val e1.val e2.val := by
  have h1 : ∀ (dc : Fin 4) (e1 e2 : Fin 13), 1 ≤ blockGet (blockPow 9) dc.val e1.val e2.val := by
    decide
  exact h1 dc e1 e2

/-- Kernel-verified exact low-period traces of `A52`. -/
private theorem blockTrace_values :
    blockTrace 2 = 4 ∧ blockTrace 3 = 24 ∧ blockTrace 4 = 12 ∧ blockTrace 5 = 40 ∧
    blockTrace 6 = 76 ∧ blockTrace 7 = 112 ∧ blockTrace 8 = 204 ∧ blockTrace 9 = 384 := by
  decide

/-- **Theorem 3(c) (Primitivity $A^{9} > 0$, Exact Traces & Universal Periodic-Orbit Growth):**
1. Every entry of `A52^9` is strictly positive (`∀ i j : Fin 52, 1 ≤ matPow A52 9 i j`).
2. Exact low-period periodic-orbit counts:
   `tr(A^2) = 4, tr(A^3) = 24, tr(A^4) = 12, tr(A^5) = 40, tr(A^6) = 76, tr(A^7) = 112, tr(A^8) = 204, tr(A^9) = 384`.
3. Universal exponential periodic-orbit lower bound for ALL `n ≥ 9`:
   `1000 * 1897^(n - 9) ≤ 2229 * 1000^(n - 9) * matTrace (matPow A52 n)`. -/
theorem SFT_primitivity_and_traces :
    (∀ i j : Fin 52, 1 ≤ matPow A52 9 i j) ∧
    (matTrace (matPow A52 2) = 4 ∧ matTrace (matPow A52 3) = 24 ∧
     matTrace (matPow A52 4) = 12 ∧ matTrace (matPow A52 5) = 40 ∧
     matTrace (matPow A52 6) = 76 ∧ matTrace (matPow A52 7) = 112 ∧
     matTrace (matPow A52 8) = 204 ∧ matTrace (matPow A52 9) = 384) ∧
    (∀ n : Nat, 9 ≤ n →
      1000 * 1897 ^ (n - 9) ≤ 2229 * 1000 ^ (n - 9) * matTrace (matPow A52 n)) := by
  have hprim : ∀ i j : Fin 52, 1 ≤ matPow A52 9 i j := by
    intro i j
    rw [matPow_eq_blockLookup 9 i j]
    unfold blockLookup
    exact blockPow9_entry_pos ⟨_, Nat.mod_lt _ (by decide)⟩ (edgeOf i) (edgeOf j)
  have htr : matTrace (matPow A52 2) = 4 ∧ matTrace (matPow A52 3) = 24 ∧
      matTrace (matPow A52 4) = 12 ∧ matTrace (matPow A52 5) = 40 ∧
      matTrace (matPow A52 6) = 76 ∧ matTrace (matPow A52 7) = 112 ∧
      matTrace (matPow A52 8) = 204 ∧ matTrace (matPow A52 9) = 384 := by
    simp only [matTrace_eq_blockTrace]
    exact blockTrace_values
  have hgrow : ∀ n : Nat, 9 ≤ n →
      1000 * 1897 ^ (n - 9) ≤ 2229 * 1000 ^ (n - 9) * matTrace (matPow A52 n) := by
    intro n hn
    let m := n - 9
    have hnm : n = m + 9 := by omega
    rw [hnm]
    -- tr(A^(m+9)) = ∑_i (A^m * A^9)_{i,i} = ∑_i ∑_k (A^m)_{i,k} * (A^9)_{k,i} ≥ ∑_i ∑_k (A^m)_{i,k} = totalWords52 m
    have htr_ge : totalWords52 m ≤ matTrace (matPow A52 (m + 9)) := by
      unfold totalWords52 matTrace
      apply finSum_le; intro i
      rw [matPow_add A52 m 9 i i]
      unfold matMul
      apply finSum_le; intro k
      have h1 := hprim k i
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ h1)
    have hcw := collatz_wielandt_lower_bound.2.2 m
    -- 1897^m * 1000 ≤ 1897^m * (1000 * 52) ≤ 1000^m * (2229 * totalWords52 m) ≤ 2229 * 1000^m * tr(A^(m+9))
    have h1 : 1000 * 1897 ^ m ≤ 1897 ^ m * (1000 * 52) := by
      rw [Nat.mul_comm 1000 (1897 ^ m)]
      exact Nat.mul_le_mul_left _ (by decide)
    have h2 : 1000 ^ m * (2229 * totalWords52 m) ≤ 2229 * 1000 ^ m * matTrace (matPow A52 (m + 9)) := by
      have heq : 1000 ^ m * (2229 * totalWords52 m) = 2229 * 1000 ^ m * totalWords52 m := by
        rw [← Nat.mul_assoc, Nat.mul_comm (1000 ^ m) 2229]
      rw [heq]
      exact Nat.mul_le_mul_left _ htr_ge
    exact Nat.le_trans h1 (Nat.le_trans hcw h2)
  exact ⟨hprim, htr, hgrow⟩

-- ============================================================================
-- Non-Vacuity Witnesses (Concrete Admissible Periodic Words in Σ_A)
-- ============================================================================

/-- Check whether a cyclic list of states in `Fin 52` is a valid periodic word in `Σ_A`. -/
def isAdmissibleCycle (w : List (Fin 52)) : Bool :=
  match w with
  | [] => false
  | h :: _ =>
    let pairs := w.zip (w.tail ++ [h])
    pairs.all (fun p => A52 p.1 p.2 == 1)

/-- Period-2 witness (`0:C -> 2:C`): `[(0, 3), (2, 3)]`. -/
example : isAdmissibleCycle [stateOf ⟨0, by decide⟩ ⟨3, by decide⟩,
    stateOf ⟨2, by decide⟩ ⟨3, by decide⟩] = true := by decide

/-- Period-3 witness (`0:L -> 1:C -> 2:R` rotated to `1:C -> 0:L -> 2:R`):
edges `(2:R->1:C)` = `(1, 2)`, `(1:C->0:L)` = `(0, 1)`, `(0:L->2:R)` = `(2, 7)`. -/
example : isAdmissibleCycle [
    stateOf ⟨1, by decide⟩ ⟨2, by decide⟩,
    stateOf ⟨0, by decide⟩ ⟨1, by decide⟩,
    stateOf ⟨2, by decide⟩ ⟨7, by decide⟩] = true := by decide

/-- Period-4 witness (`0:C -> 3:C -> 2:C -> 1:C`): `[(0,0), (3,0), (2,0), (1,0)]`. -/
example : isAdmissibleCycle [
    stateOf ⟨0, by decide⟩ ⟨0, by decide⟩,
    stateOf ⟨3, by decide⟩ ⟨0, by decide⟩,
    stateOf ⟨2, by decide⟩ ⟨0, by decide⟩,
    stateOf ⟨1, by decide⟩ ⟨0, by decide⟩] = true := by decide

/-- Non-vacuity witness for `SFT_primitivity_and_traces` at `n = 9`:
`1000 ≤ 2229 * 384`. -/
example : 1000 * 1897 ^ (9 - 9) ≤ 2229 * 1000 ^ (9 - 9) * matTrace (matPow A52 9) :=
  SFT_primitivity_and_traces.2.2 9 (Nat.le_refl 9)

end Billiards.Horseshoe
