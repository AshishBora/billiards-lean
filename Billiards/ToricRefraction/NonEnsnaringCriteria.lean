/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.ToricRefraction.UniversalVertex

/-!
# Theorem 3: Two General Non-Ensnaring Criteria for `compl_n(H)`

This file proves:
1. **Theorem 3(a) (`non_ensnaring_universal_in_H`)**: If `m ≥ 2` and `H` has a universal vertex `u`,
   then `compl_n(H)` is **not ensnaring** for every integer `n = m + 2 + 2 * r` (even gap `≥ 2`).
2. **Theorem 3(b) (`non_ensnaring_cycle_subgraph`)**: If `m ≥ 5` and the complement of `H` is
   isomorphic to a subgraph of the cycle `C_m`, then `compl_n(H)` is **not ensnaring** for every
   integer `n = m + 3 + 2 * r` (odd gap `≥ 3`).
-/

namespace Billiards.ToricRefraction

/-! ### Reusable Clockwise Shift & Window-Chain Infrastructure -/

/-- Shift a position `j : Fin n` clockwise by `k : Nat` steps. -/
def shiftCW {n : Nat} (j : Fin n) (k : Nat) : Fin n :=
  ⟨(j.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

@[simp] theorem shiftCW_zero {n : Nat} (j : Fin n) : shiftCW j 0 = j := by
  apply Fin.ext; simp [shiftCW, Nat.mod_eq_of_lt j.isLt]

theorem shiftCW_one {n : Nat} (j : Fin n) : shiftCW j 1 = shiftPos j true := rfl

theorem shiftCW_add {n : Nat} (j : Fin n) (a b : Nat) :
    shiftCW (shiftCW j a) b = shiftCW j (a + b) := by
  apply Fin.ext
  simp only [shiftCW]
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem shiftCW_succ {n : Nat} (j : Fin n) (k : Nat) :
    shiftCW j (k + 1) = shiftPos (shiftCW j k) true := by
  rw [← shiftCW_one, shiftCW_add]

theorem shiftCW_mod {n : Nat} (j : Fin n) (k : Nat) :
    shiftCW j (k % n) = shiftCW j k := by
  apply Fin.ext
  simp only [shiftCW]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem shiftCW_inj_lt {n : Nat} (j : Fin n) {a b : Nat} (ha : a < n) (hb : b < n)
    (h : shiftCW j a = shiftCW j b) : a = b := by
  have hv := congrArg Fin.val h
  simp only [shiftCW] at hv
  have hj := j.isLt
  have hmod : ∀ x < n, (j.val + x) % n = if j.val + x < n then j.val + x else j.val + x - n := by
    intro x hx
    by_cases hlt : j.val + x < n
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have h1 : j.val + x = n + (j.val + x - n) := by omega
      have h2 : j.val + x - n < n := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
  rw [hmod a ha, hmod b hb] at hv
  split at hv <;> split at hv <;> omega

theorem shiftCW_ne_of_lt {n : Nat} (j : Fin n) {a b : Nat} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    shiftCW j a ≠ shiftCW j b :=
  fun h => hne (shiftCW_inj_lt j ha hb h)

/-- **Master Positive-Stone Non-Ensnaring Lemma**:
If `G` (`n ≥ 3`) has a universal vertex `x`, and an invariant `Inv` holds at `s₀` and is preserved
by `K > 0` steps with strictly positive stone displacement, then `G` is not ensnaring. -/
theorem not_ensnaring_of_invariant_positive_stone {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {x : Fin n} (hx : G.IsUniversal x) (Inv : State n → Prop) (K : Nat) (hK : 0 < K)
    (s₀ : State n) (h0 : Inv s₀)
    (hstep : ∀ s, Inv s → Inv (stepIter G K s) ∧ 0 < netStone G s K) :
    ¬ IsEnsnaring G := by
  have hiter : ∀ t : Nat, Inv (stepIter G (t * K) s₀) ∧ (0 < t → 0 < netStone G s₀ (t * K)) := by
    intro t
    induction t with
    | zero => exact ⟨by simpa using h0, fun h => by omega⟩
    | succ t ih =>
      have hnext := hstep (stepIter G (t * K) s₀) ih.1
      refine ⟨by rw [Nat.succ_mul, stepIter_add]; exact hnext.1, fun _ => ?_⟩
      rw [Nat.succ_mul, netStone_add]
      cases t with
      | zero => simpa using hnext.2
      | succ t' =>
        have hprev := ih.2 (Nat.succ_pos t')
        have hcur := hnext.2
        omega
  rcases exists_period G s₀ with ⟨P, hP_pos, hP_eq⟩
  have hper : IsPeriod G s₀ (P * K) := by
    refine ⟨Nat.mul_pos hP_pos hK, ?_⟩
    rw [Nat.mul_comm]
    exact stepIter_mul_period G hP_eq K
  have hst_pos : 0 < netStone G s₀ (P * K) := (hiter P).2 hP_pos
  have hid := universal_net_identity (by omega) G hx hper.2
  have hrep_nz : netReplica G s₀ (P * K) x ≠ 0 := by
    intro hzero
    rw [hzero, Int.mul_zero] at hid
    omega
  exact not_isEnsnaring_of_period (by omega) G s₀ (P * K) hper x hrep_nz

/-- **Clockwise Window-Chain Lemma**:
If `s.dir = true` and `u = s.pos s.stone` is non-adjacent in `G` to `s.pos (shiftCW s.stone i)`
for all `1 ≤ i ≤ k` (`k < n`), then `stepIter G k s` carries `u` clockwise by `k` positions,
shifts the `k` passed vertices counterclockwise by `1`, leaves all other positions unchanged,
keeps `dir = true`, and has `netStone G s k = k`. -/
theorem window_chain_cw {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) (s : State n) (k : Nat)
    (hk : k < n) (hdir : s.dir = true)
    (hnonadj : ∀ i : Nat, 1 ≤ i → i ≤ k → G.adj (s.pos s.stone) (s.pos (shiftCW s.stone i)) = false) :
    let j := s.stone
    (stepIter G k s).stone = shiftCW j k ∧
    (stepIter G k s).dir = true ∧
    (stepIter G k s).pos (shiftCW j k) = s.pos j ∧
    (∀ i : Nat, i < k → (stepIter G k s).pos (shiftCW j i) = s.pos (shiftCW j (i + 1))) ∧
    (∀ i : Nat, k < i → i < n → (stepIter G k s).pos (shiftCW j i) = s.pos (shiftCW j i)) ∧
    netStone G s k = (k : Int) := by
  induction k generalizing s with
  | zero =>
    refine ⟨by simp, hdir, by simp, fun i hi => by omega, fun i _ _ => rfl, rfl⟩
  | succ k ih =>
    have hadj0 : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = false := by
      rw [hdir, ← shiftCW_one]; exact hnonadj 1 (by omega) (by omega)
    let s1 := refractStep G s
    have hs1_st : s1.stone = shiftCW s.stone 1 := by
      rw [refractStep_stone_of_false G s hadj0, hdir, shiftCW_one]
    have hs1_dir : s1.dir = true := by
      rw [refractStep_dir_of_false G s hadj0, hdir]
    have hs1_pos : s1.pos = State.swapAt s.pos s.stone (shiftCW s.stone 1) := by
      rw [refractStep_pos, hdir, shiftCW_one]
    have h01 : shiftCW s.stone 1 ≠ s.stone := by
      rw [shiftCW_one]; exact shiftPos_ne_self hn s.stone true
    have hs1_u : s1.pos s1.stone = s.pos s.stone := by
      rw [hs1_st, hs1_pos]; unfold State.swapAt; simp [h01]
    have hs1_0 : s1.pos s.stone = s.pos (shiftCW s.stone 1) := by
      rw [hs1_pos]; unfold State.swapAt; simp
    have hs1_gt : ∀ i : Nat, 2 ≤ i → i < n → s1.pos (shiftCW s.stone i) = s.pos (shiftCW s.stone i) := by
      intro i hi2 hin
      rw [hs1_pos]; unfold State.swapAt
      have hne0 : shiftCW s.stone i ≠ s.stone := by
        intro heq
        have hsh : shiftCW s.stone i = shiftCW s.stone 0 := by simpa [shiftCW_zero] using heq
        exact shiftCW_ne_of_lt s.stone hin (by omega) (by omega) hsh
      have hne1 : shiftCW s.stone i ≠ shiftCW s.stone 1 :=
        shiftCW_ne_of_lt s.stone hin (by omega) (by omega)
      simp [hne0, hne1]
    have hnonadj1 : ∀ i : Nat, 1 ≤ i → i ≤ k →
        G.adj (s1.pos s1.stone) (s1.pos (shiftCW s1.stone i)) = false := by
      intro i hi1 hik
      rw [hs1_u, hs1_st, shiftCW_add, hs1_gt (1 + i) (by omega) (by omega)]
      exact hnonadj (1 + i) (by omega) (by omega)
    have hih := ih s1 (by omega) hs1_dir hnonadj1
    rcases hih with ⟨hst_ih, hdir_ih, hu_ih, hlt_ih, hgt_ih, hnet_ih⟩
    have hstep_eq : stepIter G (k + 1) s = stepIter G k s1 := by
      rw [stepIter_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep_eq, hst_ih, hs1_st, shiftCW_add, Nat.add_comm]
    · rw [hstep_eq, hdir_ih]
    · rw [hstep_eq, ← hs1_u, ← hu_ih, hs1_st, shiftCW_add, Nat.add_comm]
    · intro i hi
      rw [hstep_eq]
      cases i with
      | zero =>
        rw [shiftCW_zero]
        have h0_eq : s.stone = shiftCW s1.stone (n - 1) := by
          rw [hs1_st, shiftCW_add, show 1 + (n - 1) = n from by omega,
              ← shiftCW_mod, Nat.mod_self, shiftCW_zero]
        rw [h0_eq, hgt_ih (n - 1) (by omega) (by omega), ← h0_eq, hs1_0]
      | succ i' =>
        have hi_eq : shiftCW s.stone (i' + 1) = shiftCW s1.stone i' := by
          rw [hs1_st, shiftCW_add, Nat.add_comm]
        rw [hi_eq, hlt_ih i' (by omega), hs1_st, shiftCW_add]
        have hge2 : 2 ≤ 1 + (i' + 1) := by omega
        rw [hs1_gt (1 + (i' + 1)) hge2 (by omega)]
        congr 1; congr 1; omega
    · intro i hik hin
      rw [hstep_eq]
      have hi_eq : shiftCW s.stone i = shiftCW s1.stone (i - 1) := by
        rw [hs1_st, shiftCW_add]; congr 1; omega
      rw [hi_eq, hgt_ih (i - 1) (by omega) (by omega), ← hi_eq, hs1_gt i (by omega) hin]
    · simp only [netStone]
      have hsd0 : stoneDelta G s = 1 := by
        unfold stoneDelta; dsimp only; rw [hadj0, hdir]; rfl
      rw [hsd0, hnet_ih, Int.natCast_succ]; omega

/-! ### Theorem 3(a): Universal Vertex in `H` (Even Gaps `n - m ≥ 2`) -/

/-- Build an explicit initial `State (m + 2)` with `u` at position `0`, the other `m - 1`
vertices of `H` at positions `1 .. m - 1`, `x₁ = m` at `m`, `x₂ = m + 1` at `m + 1`,
stone at `0`, and `dir = true`. -/
private def initState3a {m : Nat} (hm : 2 ≤ m) (u : Fin m) : State (m + 2) :=
  let u' : Fin (m + 2) := ⟨u.val, by omega⟩
  let z' : Fin (m + 2) := ⟨0, by omega⟩
  let posFn : Fin (m + 2) → Fin (m + 2) := fun i =>
    if i.val = 0 then u'
    else if i.val = u.val then z'
    else i
  { pos := posFn
    inv := posFn
    left_inv := fun i => by
      dsimp only [posFn, u', z']
      by_cases hu0 : u.val = 0
      · by_cases hi0 : i.val = 0
        · simp [hi0, hu0]; exact Fin.ext hi0.symm
        · simp [hi0, hu0]
      · by_cases hi0 : i.val = 0
        · simp [hi0, hu0]; exact Fin.ext hi0.symm
        · by_cases hiu : i.val = u.val
          · simp [hiu]; exact Fin.ext hiu.symm
          · simp [hi0, hiu]
    right_inv := fun i => by
      dsimp only [posFn, u', z']
      by_cases hu0 : u.val = 0
      · by_cases hi0 : i.val = 0
        · simp [hi0, hu0]; exact Fin.ext hi0.symm
        · simp [hi0, hu0]
      · by_cases hi0 : i.val = 0
        · simp [hi0, hu0]; exact Fin.ext hi0.symm
        · by_cases hiu : i.val = u.val
          · simp [hiu]; exact Fin.ext hiu.symm
          · simp [hi0, hiu]
    stone := ⟨0, by omega⟩
    dir := true }

/-- Base case `n = m + 2` of Theorem 3(a). -/
theorem non_ensnaring_universal_in_H_base {m : Nat} (hm : 2 ≤ m) (H : SimpleGraph m)
    {u : Fin m} (hu : H.IsUniversal u) :
    ¬ IsEnsnaring (SimpleGraph.complN m (m + 2) H) := by
  let G := SimpleGraph.complN m (m + 2) H
  let u' : Fin (m + 2) := ⟨u.val, by omega⟩
  let x1 : Fin (m + 2) := ⟨m, by omega⟩
  let x2 : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hx1_univ : G.IsUniversal x1 := SimpleGraph.complN_isUniversal H x1 (Nat.le_refl m)
  have hx2_univ : G.IsUniversal x2 := SimpleGraph.complN_isUniversal H x2 (by dsimp only [x2]; omega)
  have hu_nonadj : ∀ v : Fin (m + 2), v.val < m → v ≠ u' → G.adj u' v = false := by
    intro v hvm hvne
    have hne : u' ≠ v := Ne.symm hvne
    have hne_m : (⟨v.val, hvm⟩ : Fin m) ≠ u := fun h => hvne (Fin.ext (by simpa [u'] using congrArg Fin.val h))
    unfold G SimpleGraph.complN
    simp only [hne, ↓reduceIte, show u'.val < m from u.isLt, hvm, ↓reduceDIte]
    have hadj : H.adj u ⟨v.val, hvm⟩ = true := hu ⟨v.val, hvm⟩ hne_m
    simp [u', hadj]
  -- Invariant: `dir = true`, `pos j = u'`, `pos (shiftCW j m) = x1`, `pos (shiftCW j (m + 1)) = x2`.
  let Inv : State (m + 2) → Prop := fun s =>
    s.dir = true ∧
    s.pos s.stone = u' ∧
    s.pos (shiftCW s.stone m) = x1 ∧
    s.pos (shiftCW s.stone (m + 1)) = x2
  have hinit : Inv (initState3a hm u) := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [initState3a, u']
    · have h1 : shiftCW (initState3a hm u).stone m = x1 := by
        apply Fin.ext; simp [initState3a, shiftCW, x1, Nat.mod_eq_of_lt (by omega : m < m + 2)]
      rw [h1]; simp [initState3a, x1, show m ≠ 0 from by omega, show m ≠ u.val from by have := u.isLt; omega]
    · have h1 : shiftCW (initState3a hm u).stone (m + 1) = x2 := by
        apply Fin.ext; simp [initState3a, shiftCW, x2, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)]
      rw [h1]; simp [initState3a, x2, show m + 1 ≠ u.val from by have := u.isLt; omega]
  apply not_ensnaring_of_invariant_positive_stone (by omega) G hx1_univ Inv (m + 4) (by omega)
    (initState3a hm u) hinit
  intro s ⟨hdir, hu_pos, hx1_pos, hx2_pos⟩
  let j := s.stone
  -- Every position `shiftCW j i` for `1 ≤ i ≤ m - 1` holds a vertex `< m` distinct from `u'`.
  have hlt_m : ∀ i : Nat, 1 ≤ i → i ≤ m - 1 →
      (s.pos (shiftCW j i)).val < m ∧ s.pos (shiftCW j i) ≠ u' := by
    intro i hi1 him
    have hne0 : s.pos (shiftCW j i) ≠ u' := by
      rw [← hu_pos]; intro heq
      have hsh : shiftCW j i = shiftCW j 0 := by simpa [shiftCW_zero] using s.pos_inj heq
      exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega) hsh
    have hne_x1 : s.pos (shiftCW j i) ≠ x1 := by
      rw [← hx1_pos]; intro heq
      exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega) (s.pos_inj heq)
    have hne_x2 : s.pos (shiftCW j i) ≠ x2 := by
      rw [← hx2_pos]; intro heq
      exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega) (s.pos_inj heq)
    have hlt := (s.pos (shiftCW j i)).isLt
    have hnm : (s.pos (shiftCW j i)).val ≠ m := fun h => hne_x1 (Fin.ext h)
    have hnm1 : (s.pos (shiftCW j i)).val ≠ m + 1 := fun h => hne_x2 (Fin.ext h)
    exact ⟨by omega, hne0⟩
  -- Phase 1: `m - 2` clockwise window steps carry `u'` to `shiftCW j (m - 2)`.
  have hwc := window_chain_cw (by omega) G s (m - 2) (by omega) hdir (fun i hi1 hik => by
    rw [hu_pos]
    have h := hlt_m i hi1 (by omega)
    exact hu_nonadj _ h.1 h.2)
  let s1 := stepIter G (m - 2) s
  have hs1_st : s1.stone = shiftCW j (m - 2) := hwc.1
  have hs1_dir : s1.dir = true := hwc.2.1
  have hs1_u : s1.pos (shiftCW j (m - 2)) = u' := by rw [← hu_pos]; exact hwc.2.2.1
  have hs1_v : s1.pos (shiftCW j (m - 1)) = s.pos (shiftCW j (m - 1)) :=
    hwc.2.2.2.2.1 (m - 1) (by omega) (by omega)
  have hs1_x1 : s1.pos (shiftCW j m) = x1 := by
    rw [hwc.2.2.2.2.1 m (by omega) (by omega), hx1_pos]
  have hs1_x2 : s1.pos (shiftCW j (m + 1)) = x2 := by
    rw [hwc.2.2.2.2.1 (m + 1) (by omega) (by omega), hx2_pos]
  have hnet1 : netStone G s (m - 2) = ((m - 2 : Nat) : Int) := hwc.2.2.2.2.2
  let v := s.pos (shiftCW j (m - 1))
  have hv_lt := hlt_m (m - 1) (by omega) (by omega)
  have huv_false : G.adj u' v = false := hu_nonadj v hv_lt.1 hv_lt.2
  have hvu_false : G.adj v u' = false := by rw [G.symm]; exact huv_false
  have hu_ne_x1 : u' ≠ x1 := by intro h; have := congrArg Fin.val h; simp [u', x1] at this; omega
  have hu_ne_x2 : u' ≠ x2 := by intro h; have := congrArg Fin.val h; simp [u', x2] at this; omega
  have hv_ne_x1 : v ≠ x1 := by intro h; have := congrArg Fin.val h; simp [x1] at this; omega
  have hv_ne_x2 : v ≠ x2 := by intro h; have := congrArg Fin.val h; simp [x2] at this; omega
  -- Phase 2: 3-step flip across `x1`
  have hp1_1 : shiftPos (shiftCW j (m - 2)) true = shiftCW j (m - 1) := by
    rw [← shiftCW_succ]; congr 1; omega
  have hp1_2 : shiftPos (shiftCW j (m - 1)) true = shiftCW j m := by
    rw [← shiftCW_succ]; congr 1; omega
  have hp1_3 : shiftPos (shiftCW j m) true = shiftCW j (m + 1) := by
    rw [← shiftCW_succ]
  have hf1 := flip_three_steps (by omega) G s1
    (by rw [hs1_st, hs1_dir, hp1_1, hs1_u, hs1_v]; exact huv_false)
    (by rw [hs1_st, hs1_dir, hp1_1, hp1_2, hs1_u, hs1_x1, G.symm]; exact hx1_univ u' hu_ne_x1)
    (by rw [hs1_st, hs1_dir, hp1_1, hp1_2, hs1_v, hs1_x1, G.symm]; exact hx1_univ v hv_ne_x1)
  let s2 := stepIter G 3 s1
  have hs2_st : s2.stone = shiftCW j (m - 1) := by simpa [s2, hs1_st, hs1_dir, hp1_1] using hf1.1
  have hs2_dir : s2.dir = true := by simpa [s2, hs1_dir] using hf1.2.1
  have hs2_m2 : s2.pos (shiftCW j (m - 2)) = x1 := by
    simpa [s2, hs1_st, hs1_dir, hp1_1, hp1_2, hs1_x1] using hf1.2.2.1
  have hs2_m1 : s2.pos (shiftCW j (m - 1)) = v := by
    simpa [s2, hs1_st, hs1_dir, hp1_1, hs1_v] using hf1.2.2.2.1
  have hs2_m : s2.pos (shiftCW j m) = u' := by
    simpa [s2, hs1_st, hs1_dir, hp1_1, hp1_2, hs1_u] using hf1.2.2.2.2.1
  have hs2_m1p : s2.pos (shiftCW j (m + 1)) = x2 := by
    have hq := hf1.2.2.2.2.2.1 (shiftCW j (m + 1))
      (by rw [hs1_st]; exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega))
      (by rw [hs1_st, hs1_dir, hp1_1]; exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega))
      (by rw [hs1_st, hs1_dir, hp1_1, hp1_2]; exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega))
    rw [hq, hs1_x2]
  have hnet2 : netStone G s1 3 = 1 := by simpa [hs1_dir, dirSign] using hf1.2.2.2.2.2.2.2
  -- Phase 3: 3-step flip across `x2`
  have hf2 := flip_three_steps (by omega) G s2
    (by rw [hs2_st, hs2_dir, hp1_2, hs2_m1, hs2_m]; exact hvu_false)
    (by rw [hs2_st, hs2_dir, hp1_2, hp1_3, hs2_m1, hs2_m1p, G.symm]; exact hx2_univ v hv_ne_x2)
    (by rw [hs2_st, hs2_dir, hp1_2, hp1_3, hs2_m, hs2_m1p, G.symm]; exact hx2_univ u' hu_ne_x2)
  let s3 := stepIter G 3 s2
  have hs3_eq : stepIter G (m + 4) s = s3 := by
    have hsum : m + 4 = ((m - 2) + 3) + 3 := by omega
    rw [hsum, stepIter_add, stepIter_add]
  have hs3_st : s3.stone = shiftCW j m := by simpa [s3, hs2_st, hs2_dir, hp1_2] using hf2.1
  have hs3_dir : s3.dir = true := by simpa [s3, hs2_dir] using hf2.2.1
  have hs3_m1 : s3.pos (shiftCW j (m - 1)) = x2 := by
    simpa [s3, hs2_st, hs2_dir, hp1_2, hp1_3, hs2_m1p] using hf2.2.2.1
  have hs3_m : s3.pos (shiftCW j m) = u' := by
    simpa [s3, hs2_st, hs2_dir, hp1_2, hs2_m] using hf2.2.2.2.1
  have hs3_m2 : s3.pos (shiftCW j (m - 2)) = x1 := by
    have hq := hf2.2.2.2.2.2.1 (shiftCW j (m - 2))
      (by rw [hs2_st]; exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega))
      (by rw [hs2_st, hs2_dir, hp1_2]; exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega))
      (by rw [hs2_st, hs2_dir, hp1_2, hp1_3]; exact shiftCW_ne_of_lt j (by omega) (by omega) (by omega))
    rw [hq, hs2_m2]
  have hnet3 : netStone G s2 3 = 1 := by simpa [hs2_dir, dirSign] using hf2.2.2.2.2.2.2.2
  -- Verify `Inv s3` and `netStone G s (m + 4) = m > 0`!
  refine ⟨?_, ?_⟩
  · rw [hs3_eq]
    refine ⟨hs3_dir, by rw [hs3_st, hs3_m], ?_, ?_⟩
    · rw [hs3_st, shiftCW_add, ← shiftCW_mod]
      have hmod : (m + m) % (m + 2) = m - 2 := by
        have h1 : m + m = (m + 2) + (m - 2) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hs3_m2]
    · rw [hs3_st, shiftCW_add, ← shiftCW_mod]
      have hmod : (m + (m + 1)) % (m + 2) = m - 1 := by
        have h1 : m + (m + 1) = (m + 2) + (m - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hs3_m1]
  · have hsum : m + 4 = ((m - 2) + 3) + 3 := by omega
    rw [hsum, netStone_add, netStone_add, stepIter_add, hnet1, hnet2, hnet3]
    omega

/-- **Theorem 3(a) (Universal Vertex in `H` — Even Gaps)**:
If `m ≥ 2` and `H` has a universal vertex `u`, then `compl_n(H)` is **not ensnaring** for
every `n = m + 2 + 2 * r` (i.e., every even gap `n - m ≥ 2`). -/
theorem non_ensnaring_universal_in_H {m : Nat} (hm : 2 ≤ m) (H : SimpleGraph m)
    {u : Fin m} (hu : H.IsUniversal u) (r : Nat) :
    ¬ IsEnsnaring (SimpleGraph.complN m (m + 2 + 2 * r) H) :=
  complN_not_ensnaring_add_even (by omega) (by omega) H
    (non_ensnaring_universal_in_H_base hm H hu) r

/-! ### Theorem 3(b): Spanning Subgraph of `C_m` in `Hᶜ` (Odd Gaps `n - m ≥ 3`) -/

/-- `Hᶜ` is isomorphic to a subgraph of the `m`-cycle `C_m`: there is a bijection `σ` of `Fin m`
such that every non-edge `{σ i, σ j}` of `H` (`i ≠ j`) has cyclic distance `1` on `C_m`. -/
def ComplementSubgraphCycle {m : Nat} (H : SimpleGraph m) : Prop :=
  ∃ (σ σinv : Fin m → Fin m),
    (∀ i, σinv (σ i) = i) ∧ (∀ i, σ (σinv i) = i) ∧
    (∀ i j : Fin m, i ≠ j → H.adj (σ i) (σ j) = false →
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)

/-- Concrete initial state `S₀` for Theorem 3(b) on `m + 3` vertices (`m ≥ 5`):
block order `(s_1, s_{m-2}, s_{m-1}) x₀ (s_2, ..., s_{m-3}) x₁ (s_0) x₂`, stone at `0`, `dir = true`. -/
private def initState3b {m : Nat} (hm : 5 ≤ m) (σ σinv : Fin m → Fin m)
    (hli : ∀ i, σinv (σ i) = i) (hri : ∀ i, σ (σinv i) = i) : State (m + 3) :=
  let toIdx (p : Nat) : Nat :=
    if p = 0 then 1
    else if p = 1 then m - 2
    else if p = 2 then m - 1
    else if p < m then p - 2
    else 0
  let posFn : Fin (m + 3) → Fin (m + 3) := fun p =>
    if _ : p.val = 3 then ⟨m, by omega⟩
    else if _ : p.val = m then ⟨m + 1, by omega⟩
    else if _ : p.val = m + 2 then ⟨m + 2, by omega⟩
    else if _ : p.val = m + 1 then ⟨(σ ⟨0, by omega⟩).val, by have := (σ ⟨0, by omega⟩).isLt; omega⟩
    else if _ : p.val = 0 then ⟨(σ ⟨1, by omega⟩).val, by have := (σ ⟨1, by omega⟩).isLt; omega⟩
    else if _ : p.val = 1 then ⟨(σ ⟨m - 2, by omega⟩).val, by have := (σ ⟨m - 2, by omega⟩).isLt; omega⟩
    else if _ : p.val = 2 then ⟨(σ ⟨m - 1, by omega⟩).val, by have := (σ ⟨m - 1, by omega⟩).isLt; omega⟩
    else ⟨(σ ⟨p.val - 2, by have := p.isLt; omega⟩).val, by have := (σ ⟨p.val - 2, by have := p.isLt; omega⟩).isLt; omega⟩
  let invFn : Fin (m + 3) → Fin (m + 3) := fun v =>
    if hv : v.val < m then
      let idx := (σinv ⟨v.val, hv⟩).val
      if idx = 0 then ⟨m + 1, by omega⟩
      else if idx = 1 then ⟨0, by omega⟩
      else if idx = m - 2 then ⟨1, by omega⟩
      else if idx = m - 1 then ⟨2, by omega⟩
      else ⟨idx + 2, by have := (σinv ⟨v.val, hv⟩).isLt; omega⟩
    else if v.val = m then ⟨3, by omega⟩
    else if v.val = m + 1 then ⟨m, by omega⟩
    else ⟨m + 2, by omega⟩
  { pos := posFn
    inv := invFn
    left_inv := fun p => by
      dsimp only [posFn, invFn]
      by_cases h3 : p.val = 3
      · rw [dif_pos h3, dif_neg (by dsimp only; omega), if_pos rfl]; exact Fin.ext h3.symm
      rw [dif_neg h3]
      by_cases hm0 : p.val = m
      · rw [dif_pos hm0, dif_neg (by dsimp only; omega), if_neg (by dsimp only; omega), if_pos rfl]; exact Fin.ext hm0.symm
      rw [dif_neg hm0]
      by_cases hm2 : p.val = m + 2
      · rw [dif_pos hm2, dif_neg (by dsimp only; omega), if_neg (by dsimp only; omega), if_neg (by dsimp only; omega)]; exact Fin.ext hm2.symm
      rw [dif_neg hm2]
      by_cases hm1 : p.val = m + 1
      · rw [dif_pos hm1, dif_pos (σ ⟨0, by omega⟩).isLt]
        have hv : (σinv ⟨(σ ⟨0, by omega⟩).val, (σ ⟨0, by omega⟩).isLt⟩).val = 0 := by
          have : (⟨(σ ⟨0, by omega⟩).val, (σ ⟨0, by omega⟩).isLt⟩ : Fin m) = σ ⟨0, by omega⟩ := rfl
          rw [this, hli]
        apply Fin.ext; dsimp only; rw [if_pos hv]; exact hm1.symm
      rw [dif_neg hm1]
      by_cases h0 : p.val = 0
      · rw [dif_pos h0, dif_pos (σ ⟨1, by omega⟩).isLt]
        have hv : (σinv ⟨(σ ⟨1, by omega⟩).val, (σ ⟨1, by omega⟩).isLt⟩).val = 1 := by
          have : (⟨(σ ⟨1, by omega⟩).val, (σ ⟨1, by omega⟩).isLt⟩ : Fin m) = σ ⟨1, by omega⟩ := rfl
          rw [this, hli]
        apply Fin.ext; dsimp only; rw [if_neg (by omega), if_pos hv]; exact h0.symm
      rw [dif_neg h0]
      by_cases h1 : p.val = 1
      · rw [dif_pos h1, dif_pos (σ ⟨m - 2, by omega⟩).isLt]
        have hv : (σinv ⟨(σ ⟨m - 2, by omega⟩).val, (σ ⟨m - 2, by omega⟩).isLt⟩).val = m - 2 := by
          have : (⟨(σ ⟨m - 2, by omega⟩).val, (σ ⟨m - 2, by omega⟩).isLt⟩ : Fin m) = σ ⟨m - 2, by omega⟩ := rfl
          rw [this, hli]
        apply Fin.ext; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos hv]; exact h1.symm
      rw [dif_neg h1]
      by_cases h2 : p.val = 2
      · rw [dif_pos h2, dif_pos (σ ⟨m - 1, by omega⟩).isLt]
        have hv : (σinv ⟨(σ ⟨m - 1, by omega⟩).val, (σ ⟨m - 1, by omega⟩).isLt⟩).val = m - 1 := by
          have : (⟨(σ ⟨m - 1, by omega⟩).val, (σ ⟨m - 1, by omega⟩).isLt⟩ : Fin m) = σ ⟨m - 1, by omega⟩ := rfl
          rw [this, hli]
        apply Fin.ext; dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hv]; exact h2.symm
      rw [dif_neg h2]
      have hplt := p.isLt
      rw [dif_pos (σ ⟨p.val - 2, by omega⟩).isLt]
      have hv : (σinv ⟨(σ ⟨p.val - 2, by omega⟩).val, (σ ⟨p.val - 2, by omega⟩).isLt⟩).val = p.val - 2 := by
        have : (⟨(σ ⟨p.val - 2, by omega⟩).val, (σ ⟨p.val - 2, by omega⟩).isLt⟩ : Fin m) = σ ⟨p.val - 2, by omega⟩ := rfl
        rw [this, hli]
      apply Fin.ext; dsimp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      dsimp only; omega
    right_inv := fun v => by
      dsimp only [posFn, invFn]
      by_cases hv : v.val < m
      · rw [dif_pos hv]
        have hidx_lt := (σinv ⟨v.val, hv⟩).isLt
        by_cases h0 : (σinv ⟨v.val, hv⟩).val = 0
        · rw [if_pos h0, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
            dif_neg (by dsimp only; omega), dif_pos rfl]
          apply Fin.ext; dsimp only
          have hfin : (⟨0, by omega⟩ : Fin m) = σinv ⟨v.val, hv⟩ := Fin.ext h0.symm
          rw [hfin, hri]
        rw [if_neg h0]
        by_cases h1 : (σinv ⟨v.val, hv⟩).val = 1
        · rw [if_pos h1, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
            dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega), dif_pos rfl]
          apply Fin.ext; dsimp only
          have hfin : (⟨1, by omega⟩ : Fin m) = σinv ⟨v.val, hv⟩ := Fin.ext h1.symm
          rw [hfin, hri]
        rw [if_neg h1]
        by_cases hm2 : (σinv ⟨v.val, hv⟩).val = m - 2
        · rw [if_pos hm2, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
            dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
            dif_neg (by dsimp only; omega), dif_pos rfl]
          apply Fin.ext; dsimp only
          have hfin : (⟨m - 2, by omega⟩ : Fin m) = σinv ⟨v.val, hv⟩ := Fin.ext hm2.symm
          rw [hfin, hri]
        rw [if_neg hm2]
        by_cases hm1 : (σinv ⟨v.val, hv⟩).val = m - 1
        · rw [if_pos hm1, dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
            dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
            dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega), dif_pos rfl]
          apply Fin.ext; dsimp only
          have hfin : (⟨m - 1, by omega⟩ : Fin m) = σinv ⟨v.val, hv⟩ := Fin.ext hm1.symm
          rw [hfin, hri]
        rw [if_neg hm1]
        rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
          dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega),
          dif_neg (by dsimp only; omega)]
        apply Fin.ext; dsimp only
        have hfin : (⟨(σinv ⟨v.val, hv⟩).val + 2 - 2, by omega⟩ : Fin m) = σinv ⟨v.val, hv⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, hri]
      · rw [dif_neg hv]
        by_cases hvm : v.val = m
        · rw [if_pos hvm, dif_pos rfl]; exact Fin.ext hvm.symm
        rw [if_neg hvm]
        by_cases hvm1 : v.val = m + 1
        · rw [if_pos hvm1, dif_neg (by dsimp only; omega), dif_pos rfl]; exact Fin.ext hvm1.symm
        rw [if_neg hvm1]
        have hvm2 : v.val = m + 2 := by have := v.isLt; omega
        rw [dif_neg (by dsimp only; omega), dif_neg (by dsimp only; omega), dif_pos rfl]; exact Fin.ext hvm2.symm
    stone := ⟨0, by omega⟩
    dir := true }

set_option maxHeartbeats 400000 in
/-- Base case `n = m + 3` of Theorem 3(b): 3-flip shift invariant `S₀ → S₁ → S₂ → S₃` with
`netStone = m + 1 > 0` in `m + 7` steps. -/
theorem non_ensnaring_cycle_subgraph_base {m : Nat} (hm : 5 ≤ m) (H : SimpleGraph m)
    (hsub : ComplementSubgraphCycle H) :
    ¬ IsEnsnaring (SimpleGraph.complN m (m + 3) H) := by
  rcases hsub with ⟨σ, σinv, hli, hri, hcyc⟩
  let G := SimpleGraph.complN m (m + 3) H
  let x0 : Fin (m + 3) := ⟨m, by omega⟩
  let x1 : Fin (m + 3) := ⟨m + 1, by omega⟩
  let x2 : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hx0_univ : G.IsUniversal x0 := SimpleGraph.complN_isUniversal H x0 (Nat.le_refl m)
  have hx1_univ : G.IsUniversal x1 := SimpleGraph.complN_isUniversal H x1 (by dsimp only [x1]; omega)
  have hx2_univ : G.IsUniversal x2 := SimpleGraph.complN_isUniversal H x2 (by dsimp only [x2]; omega)
  -- `sv k i` is vertex `σ ((i + k) % m)` embedded into `Fin (m + 3)`.
  let sv : Nat → Nat → Fin (m + 3) := fun k i =>
    ⟨(σ ⟨(i + k) % m, Nat.mod_lt _ (by omega)⟩).val,
      by have := (σ ⟨(i + k) % m, Nat.mod_lt _ (by omega)⟩).isLt; omega⟩
  have hsv_ne_x : ∀ k i (x : Fin (m + 3)), m ≤ x.val → sv k i ≠ x := by
    intro k i x hx heq
    have hv := congrArg Fin.val heq
    have hlt := (σ ⟨(i + k) % m, Nat.mod_lt _ (by omega)⟩).isLt
    dsimp only [sv] at hv; omega
  -- Key non-adjacency lemma: if `a, b < m` are not adjacent on `C_m`, then `G.adj (sv k a) (sv k b) = false`!
  have hsv_nonadj : ∀ k a b : Nat, a < m → b < m → a ≠ b →
      (a + 1) % m ≠ b → (b + 1) % m ≠ a → G.adj (sv k a) (sv k b) = false := by
    intro k a b ha hb hab h1 h2
    let ia : Fin m := ⟨(a + k) % m, Nat.mod_lt _ (by omega)⟩
    let ib : Fin m := ⟨(b + k) % m, Nat.mod_lt _ (by omega)⟩
    have hne_i : ia ≠ ib := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [ia, ib] at hv
      have hkm : k % m < m := Nat.mod_lt _ (by omega)
      have hmod : ∀ x < m, (x + k) % m = if x + k % m < m then x + k % m else x + k % m - m := by
        intro x hx
        rw [Nat.add_mod, Nat.mod_eq_of_lt hx]
        by_cases hlt : x + k % m < m
        · simp [hlt, Nat.mod_eq_of_lt hlt]
        · simp only [hlt, ↓reduceIte]
          have h3 : x + k % m = m + (x + k % m - m) := by omega
          have h4 : x + k % m - m < m := by omega
          conv => lhs; rw [h3]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt h4]
      rw [hmod a ha, hmod b hb] at hv
      split at hv <;> split at hv <;> omega
    have hne_sv : sv k a ≠ sv k b := by
      intro heq
      have hσ : σ ia = σ ib := Fin.ext (by simpa [sv, ia, ib] using congrArg Fin.val heq)
      have := congrArg σinv hσ
      rw [hli, hli] at this
      exact hne_i this
    have hstep_ne : (ia.val + 1) % m ≠ ib.val ∧ (ib.val + 1) % m ≠ ia.val := by
      have hkm : k % m < m := Nat.mod_lt _ (by omega)
      have hinc : ∀ x < m, ((x + k) % m + 1) % m = ((x + 1) % m + k) % m := by
        intro x _
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      have hmod_inj : ∀ x y : Nat, x < m → y < m → (x + k) % m = (y + k) % m → x = y := by
        intro x y hx hy heq
        have hmod : ∀ z < m, (z + k) % m = if z + k % m < m then z + k % m else z + k % m - m := by
          intro z hz
          rw [Nat.add_mod, Nat.mod_eq_of_lt hz]
          by_cases hlt : z + k % m < m
          · simp [hlt, Nat.mod_eq_of_lt hlt]
          · simp only [hlt, ↓reduceIte]
            have h3 : z + k % m = m + (z + k % m - m) := by omega
            have h4 : z + k % m - m < m := by omega
            conv => lhs; rw [h3]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt h4]
        rw [hmod x hx, hmod y hy] at heq
        split at heq <;> split at heq <;> omega
      constructor
      · intro heq; dsimp only [ia, ib] at heq; rw [hinc a ha] at heq
        exact h1 (hmod_inj _ _ (Nat.mod_lt _ (by omega)) hb heq)
      · intro heq; dsimp only [ia, ib] at heq; rw [hinc b hb] at heq
        exact h2 (hmod_inj _ _ (Nat.mod_lt _ (by omega)) ha heq)
    have hH_true : H.adj (σ ia) (σ ib) = true := by
      cases hc : H.adj (σ ia) (σ ib)
      · rcases hcyc ia ib hne_i hc with h | h
        · exact absurd h hstep_ne.1
        · exact absurd h hstep_ne.2
      · rfl
    unfold G SimpleGraph.complN
    simp only [hne_sv, ↓reduceIte, show (sv k a).val < m from (σ ia).isLt,
      show (sv k b).val < m from (σ ib).isLt, ↓reduceDIte]
    have hfa : (⟨(sv k a).val, (σ ia).isLt⟩ : Fin m) = σ ia := rfl
    have hfb : (⟨(sv k b).val, (σ ib).isLt⟩ : Fin m) = σ ib := rfl
    simp [hfa, hfb, hH_true]
  -- Invariant `Inv3b s`: `s` is in configuration `S₀` shifted by `k` (with universal vertices `x0, x1, x2`).
  let Inv : State (m + 3) → Prop := fun s =>
    ∃ k : Nat,
      s.dir = true ∧
      s.pos (shiftCW s.stone 0) = sv k 1 ∧
      s.pos (shiftCW s.stone 1) = sv k (m - 2) ∧
      s.pos (shiftCW s.stone 2) = sv k (m - 1) ∧
      s.pos (shiftCW s.stone 3) = x0 ∧
      (∀ i : Nat, 4 ≤ i → i ≤ m - 1 → s.pos (shiftCW s.stone i) = sv k (i - 2)) ∧
      s.pos (shiftCW s.stone m) = x1 ∧
      s.pos (shiftCW s.stone (m + 1)) = sv k 0 ∧
      s.pos (shiftCW s.stone (m + 2)) = x2
  have hinit : Inv (initState3b hm σ σinv hli hri) := by
    refine ⟨0, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [initState3b, shiftCW, sv, show (0 : Nat) ≠ 3 from by omega, show (0 : Nat) ≠ m from by omega,
            Nat.mod_eq_of_lt (by omega : 1 < m)]
    · have hsh : shiftCW (initState3b hm σ σinv hli hri).stone 1 = ⟨1, by omega⟩ := by
        apply Fin.ext; simp [initState3b, shiftCW, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
      rw [hsh]; simp [initState3b, sv, show (1 : Nat) ≠ 3 from by omega, show (1 : Nat) ≠ m from by omega,
            show m ≠ 0 from by omega, Nat.mod_eq_of_lt (by omega : m - 2 < m)]
    · have hsh : shiftCW (initState3b hm σ σinv hli hri).stone 2 = ⟨2, by omega⟩ := by
        apply Fin.ext; simp [initState3b, shiftCW, Nat.mod_eq_of_lt (by omega : 2 < m + 3)]
      rw [hsh]; simp [initState3b, sv, show (2 : Nat) ≠ 3 from by omega, show (2 : Nat) ≠ m from by omega,
            show m ≠ 0 from by omega, show m ≠ 1 from by omega,
            Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    · have hsh : shiftCW (initState3b hm σ σinv hli hri).stone 3 = ⟨3, by omega⟩ := by
        apply Fin.ext; simp [initState3b, shiftCW, Nat.mod_eq_of_lt (by omega : 3 < m + 3)]
      rw [hsh]; simp [initState3b, x0]
    · intro i hi4 him
      have hsh : shiftCW (initState3b hm σ σinv hli hri).stone i = ⟨i, by omega⟩ := by
        apply Fin.ext; simp [initState3b, shiftCW, Nat.mod_eq_of_lt (by omega : i < m + 3)]
      rw [hsh]
      have hne3 : i ≠ 3 := by omega
      have hnem : i ≠ m := by omega
      have hnem2 : i ≠ m + 2 := by omega
      have hnem1 : i ≠ m + 1 := by omega
      have hne0 : i ≠ 0 := by omega
      have hne1 : i ≠ 1 := by omega
      have hne2 : i ≠ 2 := by omega
      simp [initState3b, sv, hne3, hnem, hnem2, hnem1, hne0, hne1, hne2,
            Nat.mod_eq_of_lt (by omega : i - 2 < m)]
    · have hsh : shiftCW (initState3b hm σ σinv hli hri).stone m = ⟨m, by omega⟩ := by
        apply Fin.ext; simp [initState3b, shiftCW, Nat.mod_eq_of_lt (by omega : m < m + 3)]
      rw [hsh]; simp [initState3b, x1, show m ≠ 3 from by omega]
    · have hsh : shiftCW (initState3b hm σ σinv hli hri).stone (m + 1) = ⟨m + 1, by omega⟩ := by
        apply Fin.ext; simp [initState3b, shiftCW, Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)]
      rw [hsh]
      simp [initState3b, sv, show m + 1 ≠ 3 from by omega]
    · have hsh : shiftCW (initState3b hm σ σinv hli hri).stone (m + 2) = ⟨m + 2, by omega⟩ := by
        apply Fin.ext; simp [initState3b, shiftCW, Nat.mod_eq_of_lt (by omega : m + 2 < m + 3)]
      rw [hsh]
      simp [initState3b, x2, show m + 2 ≠ 3 from by omega]
  apply not_ensnaring_of_invariant_positive_stone (by omega) G hx0_univ Inv (m + 7) (by omega)
    (initState3b hm σ σinv hli hri) hinit
  intro s ⟨k, hdir, hp0, hp1, hp2, hp3, hpmid, hpm, hpm1, hpm2⟩
  let j := s.stone
  -- Helper: check `1` window step + `3` flip steps = `4` steps (`S₀ → S₁`)
  have h1_m2 : G.adj (sv k 1) (sv k (m - 2)) = false :=
    hsv_nonadj k 1 (m - 2) (by omega) (by omega) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have h1_m1 : G.adj (sv k 1) (sv k (m - 1)) = false :=
    hsv_nonadj k 1 (m - 1) (by omega) (by omega) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [show m - 1 + 1 = m from by omega, Nat.mod_self]; omega)
  have hw1 := window_chain_cw (by omega) G s 1 (by omega) hdir (fun i hi1 hik => by
    have hi : i = 1 := by omega
    subst hi; rw [show s.pos s.stone = sv k 1 from by simpa [shiftCW_zero] using hp0, hp1]; exact h1_m2)
  rcases (⟨stepIter G 1 s, rfl⟩ : ∃ s1, s1 = stepIter G 1 s) with ⟨s1, hs1_def⟩
  have hs1_st : s1.stone = shiftCW j 1 := by rw [hs1_def]; exact hw1.1
  have hs1_dir : s1.dir = true := by rw [hs1_def]; exact hw1.2.1
  have hs1_0 : s1.pos (shiftCW j 0) = sv k (m - 2) := by rw [hs1_def, hw1.2.2.2.1 0 (by omega), hp1]
  have hs1_1 : s1.pos (shiftCW j 1) = sv k 1 := by
    rw [hs1_def, hw1.2.2.1]; simpa [shiftCW_zero] using hp0
  have hs1_gt : ∀ i : Nat, 1 < i → i < m + 3 → s1.pos (shiftCW j i) = s.pos (shiftCW j i) := by
    intro i h1 h2; rw [hs1_def]; exact hw1.2.2.2.2.1 i h1 h2
  have hf1 := flip_three_steps (by omega) G s1
    (by rw [hs1_st, hs1_dir, ← shiftCW_succ, hs1_1, hs1_gt 2 (by omega) (by omega), hp2]; exact h1_m1)
    (by rw [hs1_st, hs1_dir, ← shiftCW_succ, ← shiftCW_succ, hs1_1, hs1_gt 3 (by omega) (by omega), hp3, G.symm]
        exact hx0_univ _ (hsv_ne_x k 1 x0 (Nat.le_refl m)))
    (by rw [hs1_st, hs1_dir, ← shiftCW_succ, ← shiftCW_succ, hs1_gt 2 (by omega) (by omega),
            hs1_gt 3 (by omega) (by omega), hp2, hp3, G.symm]
        exact hx0_univ _ (hsv_ne_x k (m - 1) x0 (Nat.le_refl m)))
  rcases (⟨stepIter G 3 s1, rfl⟩ : ∃ S1, S1 = stepIter G 3 s1) with ⟨S1, hS1_def⟩
  have hS1_eq : stepIter G 4 s = S1 := by rw [show (4 : Nat) = 1 + 3 from rfl, stepIter_add, ← hs1_def, ← hS1_def]
  have hS1_st : S1.stone = shiftCW j 2 := by
    have h := hf1.1; rw [← hS1_def, hs1_st, hs1_dir, ← shiftCW_succ] at h; exact h
  have hS1_dir : S1.dir = true := by rw [hS1_def, hf1.2.1, hs1_dir]
  have hS1_1 : S1.pos (shiftCW j 1) = x0 := by
    have h := hf1.2.2.1; rw [← hS1_def, hs1_st, hs1_dir, ← shiftCW_succ, ← shiftCW_succ, hs1_gt 3 (by omega) (by omega), hp3] at h; exact h
  have hS1_2 : S1.pos (shiftCW j 2) = sv k (m - 1) := by
    have h := hf1.2.2.2.1; rw [← hS1_def, hs1_st, hs1_dir, ← shiftCW_succ, hs1_gt 2 (by omega) (by omega), hp2] at h; exact h
  have hS1_3 : S1.pos (shiftCW j 3) = sv k 1 := by
    have h := hf1.2.2.2.2.1; rw [← hS1_def, hs1_st, hs1_dir, ← shiftCW_succ, ← shiftCW_succ, hs1_1] at h; exact h
  have hS1_other : ∀ i : Nat, i < m + 3 → i ≠ 1 → i ≠ 2 → i ≠ 3 → S1.pos (shiftCW j i) = s1.pos (shiftCW j i) := by
    intro i hi h1 h2 h3
    rw [hS1_def]
    exact hf1.2.2.2.2.2.1 (shiftCW j i)
      (by rw [hs1_st]; exact shiftCW_ne_of_lt j hi (by omega) h1)
      (by rw [hs1_st, hs1_dir, ← shiftCW_succ]; exact shiftCW_ne_of_lt j hi (by omega) h2)
      (by rw [hs1_st, hs1_dir, ← shiftCW_succ, ← shiftCW_succ]; exact shiftCW_ne_of_lt j hi (by omega) h3)
  have hnet_p1 : netStone G s 4 = 2 := by
    rw [show (4 : Nat) = 1 + 3 from rfl, netStone_add, hw1.2.2.2.2.2, ← hs1_def]
    have h := hf1.2.2.2.2.2.2.2; rw [hs1_dir] at h; rw [h]; rfl
  -- Phase 2 (`S₁ → S₂`): `m - 4` window steps + `3` flip steps = `m - 1` steps!
  have hS1_shift : ∀ i : Nat, 1 ≤ i → i ≤ m - 3 → S1.pos (shiftCW S1.stone i) = sv k i := by
    intro i hi1 him3
    rw [hS1_st, shiftCW_add]
    by_cases h1 : i = 1
    · subst h1; exact hS1_3
    · rw [hS1_other (2 + i) (by omega) (by omega) (by omega) (by omega),
          hs1_gt (2 + i) (by omega) (by omega), hpmid (2 + i) (by omega) (by omega)]
      congr 1; omega
  have hw2 := window_chain_cw (by omega) G S1 (m - 4) (by omega) hS1_dir (fun i hi1 hik => by
    rw [hS1_st, hS1_2, ← hS1_st, hS1_shift i hi1 (by omega)]
    exact hsv_nonadj k (m - 1) i (by omega) (by omega) (by omega)
      (by rw [show m - 1 + 1 = m from by omega, Nat.mod_self]; omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
  rcases (⟨stepIter G (m - 4) S1, rfl⟩ : ∃ s2, s2 = stepIter G (m - 4) S1) with ⟨s2, hs2_def⟩
  have hs2_st : s2.stone = shiftCW j (m - 2) := by
    rw [hs2_def, hw2.1, hS1_st, shiftCW_add]; congr 1; omega
  have hs2_dir : s2.dir = true := by rw [hs2_def]; exact hw2.2.1
  have hs2_m2 : s2.pos (shiftCW j (m - 2)) = sv k (m - 1) := by
    have h := hw2.2.2.1; rw [← hs2_def, hS1_st, shiftCW_add, show 2 + (m - 4) = m - 2 from by omega, hS1_2] at h; exact h
  have hs2_m1 : s2.pos (shiftCW j (m - 1)) = sv k (m - 3) := by
    have h := hw2.2.2.2.2.1 (m - 3) (by omega) (by omega)
    have hidx : shiftCW S1.stone (m - 3) = shiftCW j (m - 1) := by
      rw [hS1_st, shiftCW_add]; congr 1; omega
    rw [hs2_def, ← hidx, h, hS1_shift (m - 3) (by omega) (by omega)]
  have hs2_m : s2.pos (shiftCW j m) = x1 := by
    have h := hw2.2.2.2.2.1 (m - 2) (by omega) (by omega)
    rw [← hs2_def, hS1_st, shiftCW_add, show 2 + (m - 2) = m from by omega] at h
    rw [h, hS1_other m (by omega) (by omega) (by omega) (by omega), hs1_gt m (by omega) (by omega), hpm]
  have hs2_m1p : s2.pos (shiftCW j (m + 1)) = sv k 0 := by
    have h := hw2.2.2.2.2.1 (m - 1) (by omega) (by omega)
    rw [← hs2_def, hS1_st, shiftCW_add, show 2 + (m - 1) = m + 1 from by omega] at h
    rw [h, hS1_other (m + 1) (by omega) (by omega) (by omega) (by omega), hs1_gt (m + 1) (by omega) (by omega), hpm1]
  have hs2_m2p : s2.pos (shiftCW j (m + 2)) = x2 := by
    have h := hw2.2.2.2.2.1 m (by omega) (by omega)
    rw [← hs2_def, hS1_st, shiftCW_add, show 2 + m = m + 2 from by omega] at h
    rw [h, hS1_other (m + 2) (by omega) (by omega) (by omega) (by omega), hs1_gt (m + 2) (by omega) (by omega), hpm2]
  have hs2_0 : s2.pos (shiftCW j 0) = sv k (m - 2) := by
    have h := hw2.2.2.2.2.1 (m + 1) (by omega) (by omega)
    have hmod : (2 + (m + 1)) % (m + 3) = 0 := by
      rw [show 2 + (m + 1) = m + 3 from by omega, Nat.mod_self]
    rw [← hs2_def, hS1_st, shiftCW_add, ← shiftCW_mod, hmod] at h
    rw [h, hS1_other 0 (by omega) (by omega) (by omega) (by omega), hs1_0]
  have hs2_1 : s2.pos (shiftCW j 1) = x0 := by
    have h := hw2.2.2.2.2.1 (m + 2) (by omega) (by omega)
    rw [← hs2_def, hS1_st, shiftCW_add, ← shiftCW_mod] at h
    have hmod : (2 + (m + 2)) % (m + 3) = 1 := by
      have : 2 + (m + 2) = (m + 3) + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h
    rw [h, hS1_1]
  have hs2_mid : ∀ i : Nat, 2 ≤ i → i ≤ m - 3 → s2.pos (shiftCW j i) = sv k (i - 1) := by
    intro i hi2 him3
    have h := hw2.2.2.2.1 (i - 2) (by omega)
    have hidx : shiftCW S1.stone (i - 2) = shiftCW j i := by
      rw [hS1_st, shiftCW_add]; congr 1; omega
    rw [hs2_def, ← hidx, h, hS1_shift (i - 2 + 1) (by omega) (by omega)]
    congr 1; omega
  -- Flip across `x1`:
  have hm1_m3 : G.adj (sv k (m - 1)) (sv k (m - 3)) = false :=
    hsv_nonadj k (m - 1) (m - 3) (by omega) (by omega) (by omega)
      (by rw [show m - 1 + 1 = m from by omega, Nat.mod_self]; omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hf2 := flip_three_steps (by omega) G s2
    (by rw [hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega, hs2_m2, hs2_m1]; exact hm1_m3)
    (by rw [hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega,
            ← shiftCW_succ, show m - 1 + 1 = m from by omega, hs2_m2, hs2_m, G.symm]
        exact hx1_univ _ (hsv_ne_x k (m - 1) x1 (by dsimp only [x1]; omega)))
    (by rw [hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega,
            ← shiftCW_succ, show m - 1 + 1 = m from by omega, hs2_m1, hs2_m, G.symm]
        exact hx1_univ _ (hsv_ne_x k (m - 3) x1 (by dsimp only [x1]; omega)))
  rcases (⟨stepIter G 3 s2, rfl⟩ : ∃ S2, S2 = stepIter G 3 s2) with ⟨S2, hS2_def⟩
  have hS2_eq : stepIter G (m - 1) S1 = S2 := by
    rw [show m - 1 = (m - 4) + 3 from by omega, stepIter_add, ← hs2_def, ← hS2_def]
  have hS2_st : S2.stone = shiftCW j (m - 1) := by
    have h := hf2.1; rw [← hS2_def, hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega] at h; exact h
  have hS2_dir : S2.dir = true := by rw [hS2_def, hf2.2.1, hs2_dir]
  have hS2_m2 : S2.pos (shiftCW j (m - 2)) = x1 := by
    have h := hf2.2.2.1
    rw [← hS2_def, hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega,
        ← shiftCW_succ, show m - 1 + 1 = m from by omega, hs2_m] at h; exact h
  have hS2_m1 : S2.pos (shiftCW j (m - 1)) = sv k (m - 3) := by
    have h := hf2.2.2.2.1
    rw [← hS2_def, hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega, hs2_m1] at h; exact h
  have hS2_m : S2.pos (shiftCW j m) = sv k (m - 1) := by
    have h := hf2.2.2.2.2.1
    rw [← hS2_def, hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega,
        ← shiftCW_succ, show m - 1 + 1 = m from by omega, hs2_m2] at h; exact h
  have hS2_other : ∀ i : Nat, i < m + 3 → i ≠ m - 2 → i ≠ m - 1 → i ≠ m →
      S2.pos (shiftCW j i) = s2.pos (shiftCW j i) := by
    intro i hi h1 h2 h3
    rw [hS2_def]
    exact hf2.2.2.2.2.2.1 (shiftCW j i)
      (by rw [hs2_st]; exact shiftCW_ne_of_lt j hi (by omega) h1)
      (by rw [hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega]
          exact shiftCW_ne_of_lt j hi (by omega) h2)
      (by rw [hs2_st, hs2_dir, ← shiftCW_succ, show m - 2 + 1 = m - 1 from by omega,
              ← shiftCW_succ, show m - 1 + 1 = m from by omega]
          exact shiftCW_ne_of_lt j hi (by omega) h3)
  have hnet_p2 : netStone G S1 (m - 1) = ((m - 4 : Nat) : Int) + 1 := by
    rw [show m - 1 = (m - 4) + 3 from by omega, netStone_add, hw2.2.2.2.2.2, ← hs2_def]
    have h := hf2.2.2.2.2.2.2.2; rw [hs2_dir] at h; rw [h]; rfl
  clear hw2 hf2
  -- Phase 3 (`S₂ → S₃`): `1` window step + `3` flip steps = `4` steps!
  have hm3_m1 : G.adj (sv k (m - 3)) (sv k (m - 1)) = false := by rw [G.symm]; exact hm1_m3
  have hm3_0 : G.adj (sv k (m - 3)) (sv k 0) = false :=
    hsv_nonadj k (m - 3) 0 (by omega) (by omega) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hw3 := window_chain_cw (by omega) G S2 1 (by omega) hS2_dir (fun i hi1 hik => by
    have hi : i = 1 := by omega
    rw [hi, hS2_st, shiftCW_add, show m - 1 + 1 = m from by omega, hS2_m1, hS2_m]; exact hm3_m1)
  rcases (⟨stepIter G 1 S2, rfl⟩ : ∃ s3, s3 = stepIter G 1 S2) with ⟨s3, hs3_def⟩
  have hs3_st : s3.stone = shiftCW j m := by
    rw [hs3_def, hw3.1, hS2_st, shiftCW_add, show m - 1 + 1 = m from by omega]
  have hs3_dir : s3.dir = true := by rw [hs3_def]; exact hw3.2.1
  have hs3_m1 : s3.pos (shiftCW j (m - 1)) = sv k (m - 1) := by
    have h := hw3.2.2.2.1 0 (by omega)
    rw [← hs3_def, hS2_st, shiftCW_zero, shiftCW_add, show m - 1 + 1 = m from by omega, hS2_m] at h; exact h
  have hs3_m : s3.pos (shiftCW j m) = sv k (m - 3) := by
    have h := hw3.2.2.1
    rw [← hs3_def, hS2_st, shiftCW_add, show m - 1 + 1 = m from by omega, hS2_m1] at h; exact h
  have hs3_gt : ∀ i : Nat, i < m + 3 → i ≠ m - 1 → i ≠ m → s3.pos (shiftCW j i) = S2.pos (shiftCW j i) := by
    intro i hi h1 h2
    have hdist : ∃ r, 1 < r ∧ r < m + 3 ∧ shiftCW S2.stone r = shiftCW j i := by
      by_cases hge : m - 1 ≤ i
      · refine ⟨i - (m - 1), by omega, by omega, ?_⟩
        rw [hS2_st, shiftCW_add]; congr 1; omega
      · refine ⟨i + 4, by omega, by omega, ?_⟩
        rw [hS2_st, shiftCW_add, ← shiftCW_mod]
        have hmod : (m - 1 + (i + 4)) % (m + 3) = i := by
          have : m - 1 + (i + 4) = (m + 3) + i := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
    rcases hdist with ⟨r, hr1, hr2, hr_eq⟩
    rw [hs3_def, ← hr_eq, hw3.2.2.2.2.1 r hr1 hr2]
  have hs3_m1p : s3.pos (shiftCW j (m + 1)) = sv k 0 := by
    rw [hs3_gt (m + 1) (by omega) (by omega) (by omega),
        hS2_other (m + 1) (by omega) (by omega) (by omega) (by omega), hs2_m1p]
  have hs3_m2p : s3.pos (shiftCW j (m + 2)) = x2 := by
    rw [hs3_gt (m + 2) (by omega) (by omega) (by omega),
        hS2_other (m + 2) (by omega) (by omega) (by omega) (by omega), hs2_m2p]
  have hf3 := flip_three_steps (by omega) G s3
    (by rw [hs3_st, hs3_dir, ← shiftCW_succ, hs3_m, hs3_m1p]; exact hm3_0)
    (by rw [hs3_st, hs3_dir, ← shiftCW_succ, ← shiftCW_succ, hs3_m, hs3_m2p, G.symm]
        exact hx2_univ _ (hsv_ne_x k (m - 3) x2 (by dsimp only [x2]; omega)))
    (by rw [hs3_st, hs3_dir, ← shiftCW_succ, ← shiftCW_succ, hs3_m1p, hs3_m2p, G.symm]
        exact hx2_univ _ (hsv_ne_x k 0 x2 (by dsimp only [x2]; omega)))
  rcases (⟨stepIter G 3 s3, rfl⟩ : ∃ S3, S3 = stepIter G 3 s3) with ⟨S3, hS3_def⟩
  have hS3_eq : stepIter G (m + 7) s = S3 := by
    have hsum : m + 7 = (4 + (m - 1)) + (1 + 3) := by omega
    rw [hsum, stepIter_add, stepIter_add, stepIter_add, hS1_eq, hS2_eq, ← hs3_def, ← hS3_def]
  have hS3_st : S3.stone = shiftCW j (m + 1) := by
    have h := hf3.1; rw [← hS3_def, hs3_st, hs3_dir, ← shiftCW_succ] at h; exact h
  have hS3_dir : S3.dir = true := by rw [hS3_def, hf3.2.1, hs3_dir]
  have hS3_m : S3.pos (shiftCW j m) = x2 := by
    have h := hf3.2.2.1; rw [← hS3_def, hs3_st, hs3_dir, ← shiftCW_succ, ← shiftCW_succ, hs3_m2p] at h; exact h
  have hS3_m1p : S3.pos (shiftCW j (m + 1)) = sv k 0 := by
    have h := hf3.2.2.2.1; rw [← hS3_def, hs3_st, hs3_dir, ← shiftCW_succ, hs3_m1p] at h; exact h
  have hS3_m2p : S3.pos (shiftCW j (m + 2)) = sv k (m - 3) := by
    have h := hf3.2.2.2.2.1; rw [← hS3_def, hs3_st, hs3_dir, ← shiftCW_succ, ← shiftCW_succ, hs3_m] at h; exact h
  have hS3_other : ∀ i : Nat, i < m + 3 → i ≠ m → i ≠ m + 1 → i ≠ m + 2 →
      S3.pos (shiftCW j i) = s3.pos (shiftCW j i) := by
    intro i hi h1 h2 h3
    rw [hS3_def]
    exact hf3.2.2.2.2.2.1 (shiftCW j i)
      (by rw [hs3_st]; exact shiftCW_ne_of_lt j hi (by omega) h1)
      (by rw [hs3_st, hs3_dir, ← shiftCW_succ]; exact shiftCW_ne_of_lt j hi (by omega) h2)
      (by rw [hs3_st, hs3_dir, ← shiftCW_succ, ← shiftCW_succ]; exact shiftCW_ne_of_lt j hi (by omega) h3)
  have hnet_p3 : netStone G S2 4 = 2 := by
    rw [show (4 : Nat) = 1 + 3 from rfl, netStone_add, hw3.2.2.2.2.2, ← hs3_def]
    have h := hf3.2.2.2.2.2.2.2; rw [hs3_dir] at h; rw [h]; rfl
  clear hw3 hf3
  -- Helper: `sv (k + (m - 1)) a = sv k ((a + m - 1) % m)`!
  have hsv_shift : ∀ a b : Nat, (a + (m - 1)) % m = b % m → sv (k + (m - 1)) a = sv k b := by
    intro a b hab
    apply Fin.ext; dsimp only [sv]
    have hidx : (⟨(a + (k + (m - 1))) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
        ⟨(b + k) % m, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only
      have h1 : (a + (k + (m - 1))) % m = ((a + (m - 1)) % m + k) % m := by
        rw [Nat.mod_add_mod]; congr 1; omega
      rw [h1, hab, Nat.mod_add_mod]
    rw [hidx]
  -- Verify `Inv S3` with `k' = k + (m - 1)` and `netStone G s (m + 7) = m + 1 > 0`!
  refine ⟨?_, ?_⟩
  · rw [hS3_eq]
    refine ⟨k + (m - 1), hS3_dir, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [shiftCW_zero, hS3_st, hS3_m1p]
      exact (hsv_shift 1 0 (by rw [show 1 + (m - 1) = m from by omega, Nat.mod_self, Nat.zero_mod])).symm
    · rw [hS3_st, shiftCW_add, hS3_m2p]
      exact (hsv_shift (m - 2) (m - 3) (by
        have : m - 2 + (m - 1) = m + (m - 3) := by omega
        rw [this, Nat.add_mod_left])).symm
    · rw [hS3_st, shiftCW_add, ← shiftCW_mod, show (m + 1 + 2) % (m + 3) = 0 from Nat.mod_self _]
      rw [hS3_other 0 (by omega) (by omega) (by omega) (by omega),
          hs3_gt 0 (by omega) (by omega) (by omega),
          hS2_other 0 (by omega) (by omega) (by omega) (by omega), hs2_0]
      exact (hsv_shift (m - 1) (m - 2) (by
        have : m - 1 + (m - 1) = m + (m - 2) := by omega
        rw [this, Nat.add_mod_left])).symm
    · rw [hS3_st, shiftCW_add, ← shiftCW_mod]
      have hmod : (m + 1 + 3) % (m + 3) = 1 := by
        have : m + 1 + 3 = (m + 3) + 1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hS3_other 1 (by omega) (by omega) (by omega) (by omega),
          hs3_gt 1 (by omega) (by omega) (by omega),
          hS2_other 1 (by omega) (by omega) (by omega) (by omega), hs2_1]
    · intro i hi4 him1
      rw [hS3_st, shiftCW_add, ← shiftCW_mod]
      have hmod : (m + 1 + i) % (m + 3) = i - 2 := by
        have : m + 1 + i = (m + 3) + (i - 2) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hS3_other (i - 2) (by omega) (by omega) (by omega) (by omega),
          hs3_gt (i - 2) (by omega) (by omega) (by omega),
          hS2_other (i - 2) (by omega) (by omega) (by omega) (by omega),
          hs2_mid (i - 2) (by omega) (by omega)]
      exact (hsv_shift (i - 2) (i - 2 - 1) (by
        have : i - 2 + (m - 1) = m + (i - 2 - 1) := by omega
        rw [this, Nat.add_mod_left])).symm
    · rw [hS3_st, shiftCW_add, ← shiftCW_mod]
      have hmod : (m + 1 + m) % (m + 3) = m - 2 := by
        have : m + 1 + m = (m + 3) + (m - 2) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hS3_other (m - 2) (by omega) (by omega) (by omega) (by omega),
          hs3_gt (m - 2) (by omega) (by omega) (by omega), hS2_m2]
    · rw [hS3_st, shiftCW_add, ← shiftCW_mod]
      have hmod : (m + 1 + (m + 1)) % (m + 3) = m - 1 := by
        have : m + 1 + (m + 1) = (m + 3) + (m - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hS3_other (m - 1) (by omega) (by omega) (by omega) (by omega), hs3_m1]
      exact (hsv_shift 0 (m - 1) (by simp)).symm
    · rw [hS3_st, shiftCW_add, ← shiftCW_mod]
      have hmod : (m + 1 + (m + 2)) % (m + 3) = m := by
        have : m + 1 + (m + 2) = (m + 3) + m := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, hS3_m]
  · have hsum : m + 7 = (4 + (m - 1)) + 4 := by omega
    rw [hsum, netStone_add, netStone_add, hnet_p1, stepIter_add, hS1_eq, hnet_p2, hS2_eq, hnet_p3]
    omega

/-- **Theorem 3(b) (Spanning Subgraph of `C_m` in `Hᶜ` — Odd Gaps `≥ 3`)**:
If `m ≥ 5` and the complement of `H` is isomorphic to a subgraph of `C_m`, then
`compl_n(H)` is **not ensnaring** for every `n = m + 3 + 2 * r` (every odd gap `n - m ≥ 3`). -/
theorem non_ensnaring_cycle_subgraph {m : Nat} (hm : 5 ≤ m) (H : SimpleGraph m)
    (hsub : ComplementSubgraphCycle H) (r : Nat) :
    ¬ IsEnsnaring (SimpleGraph.complN m (m + 3 + 2 * r) H) :=
  complN_not_ensnaring_add_even (by omega) (by omega) H
    (non_ensnaring_cycle_subgraph_base hm H hsub) r

end Billiards.ToricRefraction
