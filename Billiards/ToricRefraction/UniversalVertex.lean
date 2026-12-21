/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.ToricRefraction.Defs

/-!
# Theorems 1 & 2: Universal-Vertex Winding Identity and Parity Monotonicity

This file proves:
1. **Theorem 1 (`universal_winding_identity`)**: For any simple graph `G` on `n ≥ 3` vertices
   containing a universal vertex `x`, every periodic orbit `O` of `Θ_G` satisfies
   `(n - 2) * w_O(x) = -2 * w_O(stone)`.
   - Corollary (`not_revolutionary_of_universal`): No ensnaring graph with a universal vertex
     is revolutionary.
   - Corollary (`complN_not_revolutionary`): `compl_n(H)` is never revolutionary for `n > |V(H)|`,
     `n ≥ 3`.
2. **Theorem 2 (`universal_pair_monotonicity`)**: For any simple graph `G` on `n ≥ 3` vertices,
   if `G ∨ K₂` is ensnaring, then `G` is ensnaring and non-revolutionary.
   - Corollary (`complN_parity_monotonicity`): For `m ≤ n` and `3 ≤ n`, if `compl_{n+2}(H)` is
     ensnaring then `compl_n(H)` is ensnaring and non-revolutionary (exact replacement for
     Defant–Liu Conjecture 8.3).
-/

namespace Billiards.ToricRefraction

/-! ### Theorem 1: Universal-Vertex Winding Identity -/

/-- Exact single-state potential `φ(d)` where `d = cyclicDist (s.inv x) s.stone`:
`φ(0) = n`, and `φ(d) = 2 * d` for `1 ≤ d ≤ n - 1`. -/
def univPotential {n : Nat} (x : Fin n) (s : State n) : Int :=
  let d := cyclicDist (s.inv x) s.stone
  if d = 0 then (n : Int) else 2 * (d : Int)

theorem univPotential_step {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    {x : Fin n} (hx : G.IsUniversal x) (s : State n) :
    ((n : Int) - 2) * replicaDelta s x + 2 * stoneDelta G s =
      univPotential x (refractStep G s) - univPotential x s := by
  have hjk : shiftPos s.stone s.dir ≠ s.stone := shiftPos_ne_self hn s.stone s.dir
  have hba : s.pos (shiftPos s.stone s.dir) ≠ s.pos s.stone := fun he => hjk (s.pos_inj he)
  by_cases hxa : x = s.pos s.stone
  · -- Case 1: `x` is at `s.stone`. Since `x` is universal, the step is a refraction.
    have hxb : s.pos (shiftPos s.stone s.dir) ≠ x := by
      intro h; apply hjk; exact s.pos_inj (h.trans hxa)
    have hadj : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true := by
      rw [← hxa]; exact hx _ hxb
    have hrep : replicaDelta s x = dirSign s.dir := by
      unfold replicaDelta; simp [hxa]
    have hst : stoneDelta G s = 0 := by
      unfold stoneDelta; simp [hadj]
    have hst' : (refractStep G s).stone = s.stone := by
      unfold refractStep; simp [hadj]
    have hinv_s : s.inv x = s.stone := by rw [hxa, s.left_inv]
    have hinv' : (refractStep G s).inv x = shiftPos s.stone s.dir := by
      unfold refractStep State.swapPositions State.swapVal
      simp [hadj, hxa, s.left_inv]
    have hd0 : cyclicDist (s.inv x) s.stone = 0 := by
      rw [hinv_s, cyclicDist_eq_zero_iff]
    rw [hrep, hst]
    unfold univPotential
    rw [hst', hinv', hd0]
    simp only [↓reduceIte, Int.mul_zero, Int.add_zero]
    cases hd : s.dir
    · have hd1 : cyclicDist (shiftPos s.stone false) s.stone = 1 := by
        rw [cyclicDist_shiftPos_left_false, (cyclicDist_eq_zero_iff _ _).mpr rfl]
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [hd1]; simp [dirSign]; omega
    · have hd1 : cyclicDist (shiftPos s.stone true) s.stone = n - 1 := by
        rw [cyclicDist_shiftPos_left_true, (cyclicDist_eq_zero_iff _ _).mpr rfl]
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have hne0 : n - 1 ≠ 0 := by omega
      rw [hd1]; simp [dirSign, hne0]; omega
  · by_cases hxb : x = s.pos (shiftPos s.stone s.dir)
    · -- Case 2: `x` is at `shiftPos s.stone s.dir`. Must be a refraction.
      have hne : s.pos s.stone ≠ x := Ne.symm hxa
      have hadj : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true := by
        rw [← hxb, G.symm]; exact hx _ hne
      have hrep : replicaDelta s x = -dirSign s.dir := by
        unfold replicaDelta; simp [hxb, hba]
      have hst : stoneDelta G s = 0 := by
        unfold stoneDelta; simp [hadj]
      have hst' : (refractStep G s).stone = s.stone := by
        unfold refractStep; simp [hadj]
      have hinv_s : s.inv x = shiftPos s.stone s.dir := by rw [hxb, s.left_inv]
      have hinv' : (refractStep G s).inv x = s.stone := by
        unfold refractStep State.swapPositions State.swapVal
        simp [hadj, hxb, hba, s.left_inv]
      have hd0' : cyclicDist ((refractStep G s).inv x) (refractStep G s).stone = 0 := by
        rw [hinv', hst', cyclicDist_eq_zero_iff]
      rw [hrep, hst]
      unfold univPotential
      rw [hd0', hinv_s]
      simp only [↓reduceIte, Int.mul_zero, Int.add_zero]
      cases hd : s.dir
      · have hd1 : cyclicDist (shiftPos s.stone false) s.stone = 1 := by
          rw [cyclicDist_shiftPos_left_false, (cyclicDist_eq_zero_iff _ _).mpr rfl]
          simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [hd1]; simp [dirSign]
      · have hd1 : cyclicDist (shiftPos s.stone true) s.stone = n - 1 := by
          rw [cyclicDist_shiftPos_left_true, (cyclicDist_eq_zero_iff _ _).mpr rfl]
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have hne0 : n - 1 ≠ 0 := by omega
        rw [hd1]; simp [dirSign, hne0]; omega
    · -- Case 3: `x` is neither at `s.stone` nor at `shiftPos s.stone s.dir`.
      have hrep : replicaDelta s x = 0 := by
        unfold replicaDelta; simp [hxa, hxb]
      have hinv' : (refractStep G s).inv x = s.inv x := by
        unfold refractStep State.swapPositions State.swapVal
        by_cases hadj : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true <;>
          simp [hadj, hxa, hxb]
      have hne_s : s.inv x ≠ s.stone := fun h => hxa (by rw [← h, s.right_inv])
      have hne_k : s.inv x ≠ shiftPos s.stone s.dir := fun h => hxb (by rw [← h, s.right_inv])
      have hd_ne0 : cyclicDist (s.inv x) s.stone ≠ 0 := by
        intro h; exact hne_s ((cyclicDist_eq_zero_iff _ _).mp h)
      have hd_lt : cyclicDist (s.inv x) s.stone < n := cyclicDist_lt _ _
      by_cases hadj : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true
      · have hst : stoneDelta G s = 0 := by unfold stoneDelta; simp [hadj]
        have hst' : (refractStep G s).stone = s.stone := by unfold refractStep; simp [hadj]
        rw [hrep, hst]; unfold univPotential; rw [hinv', hst']; omega
      · have hst : stoneDelta G s = dirSign s.dir := by unfold stoneDelta; simp [hadj]
        have hst' : (refractStep G s).stone = shiftPos s.stone s.dir := by
          unfold refractStep; simp [hadj]
        have hd'_ne0 : cyclicDist (s.inv x) (shiftPos s.stone s.dir) ≠ 0 := by
          intro h; exact hne_k ((cyclicDist_eq_zero_iff _ _).mp h)
        rw [hrep, hst]; unfold univPotential; rw [hinv', hst']
        simp only [hd_ne0, hd'_ne0, ↓reduceIte, Int.mul_zero, Int.zero_add]
        cases hd : s.dir
        · rw [hd] at hd'_ne0
          have hd' : cyclicDist (s.inv x) (shiftPos s.stone false) =
              (cyclicDist (s.inv x) s.stone + n - 1) % n :=
            cyclicDist_shiftPos_right_false _ _
          rw [hd'] at hd'_ne0 ⊢
          have h1 : cyclicDist (s.inv x) s.stone + n - 1 = n + (cyclicDist (s.inv x) s.stone - 1) := by
            omega
          have hlt_sub : cyclicDist (s.inv x) s.stone - 1 < n := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub] at hd'_ne0 ⊢
          simp [dirSign]; omega
        · rw [hd] at hd'_ne0
          have hd' : cyclicDist (s.inv x) (shiftPos s.stone true) =
              (cyclicDist (s.inv x) s.stone + 1) % n :=
            cyclicDist_shiftPos_right_true _ _
          rw [hd'] at hd'_ne0 ⊢
          have hlt1 : cyclicDist (s.inv x) s.stone + 1 < n :=
            Classical.byContradiction fun hge => by
              have heq : cyclicDist (s.inv x) s.stone + 1 = n := by omega
              rw [heq, Nat.mod_self] at hd'_ne0
              exact hd'_ne0 rfl
          rw [Nat.mod_eq_of_lt hlt1]
          simp [dirSign]; omega

theorem univPotential_iter {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    {x : Fin n} (hx : G.IsUniversal x) (s : State n) (t : Nat) :
    ((n : Int) - 2) * netReplica G s t x + 2 * netStone G s t =
      univPotential x (stepIter G t s) - univPotential x s := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    simp only [netReplica, netStone, stepIter_succ]
    have h1 := univPotential_step hn G hx s
    have h2 := ih (refractStep G s)
    rw [Int.mul_add]
    omega

/-- Exact net-displacement form of Theorem 1 on any closed orbit. -/
theorem universal_net_identity {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    {x : Fin n} (hx : G.IsUniversal x) {s : State n} {P : Nat} (hP : stepIter G P s = s) :
    ((n : Int) - 2) * netReplica G s P x = -2 * netStone G s P := by
  have h := univPotential_iter hn G hx s P
  rw [hP] at h
  omega

/-- **Theorem 1 (Universal-Vertex Winding Identity)**:
For any simple graph `G` on `n ≥ 3` vertices with a universal vertex `x` and any periodic orbit
`(s, P)` of `Θ_G`, `(n - 2) * w_O(x) = -2 * w_O(stone)`. -/
theorem universal_winding_identity {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {x : Fin n} (hx : G.IsUniversal x) {s : State n} {P : Nat} (hP : IsPeriod G s P) :
    ((n : Int) - 2) * windingReplica G s P x = -2 * windingStone G s P := by
  have hnet := universal_net_identity (by omega) G hx hP.2
  rw [← mul_windingReplica_eq (by omega) G hP.2 x, ← mul_windingStone_eq G hP.2] at hnet
  have hmul : (n : Int) * (((n : Int) - 2) * windingReplica G s P x + 2 * windingStone G s P) = 0 := by
    have h1 : (n : Int) * (((n : Int) - 2) * windingReplica G s P x + 2 * windingStone G s P) =
        ((n : Int) - 2) * ((n : Int) * windingReplica G s P x) +
        2 * ((n : Int) * windingStone G s P) := by
      rw [Int.mul_add]
      have ha : (n : Int) * (((n : Int) - 2) * windingReplica G s P x) =
          ((n : Int) - 2) * ((n : Int) * windingReplica G s P x) := by
        rw [← Int.mul_assoc, Int.mul_comm (n : Int) ((n : Int) - 2), Int.mul_assoc]
      have hb : (n : Int) * (2 * windingStone G s P) =
          2 * ((n : Int) * windingStone G s P) := by
        rw [← Int.mul_assoc, Int.mul_comm (n : Int) 2, Int.mul_assoc]
      rw [ha, hb]
    rw [h1]; omega
  rcases Int.mul_eq_zero.mp hmul with h0 | h0
  · omega
  · omega

/-- **Corollary of Theorem 1**: No ensnaring graph on `n ≥ 3` vertices with a universal vertex
is revolutionary. -/
theorem not_revolutionary_of_universal {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {x : Fin n} (hx : G.IsUniversal x) : ¬ IsRevolutionary G := by
  rintro ⟨hens, s, P, hP, hstone⟩
  have hwx : windingReplica G s P x = 0 := hens s P hP x
  have hid := universal_winding_identity hn G hx hP
  rw [hwx, Int.mul_zero] at hid
  omega

/-- **Corollary of Theorem 1**: `compl_n(H)` is never revolutionary when `n > m` and `n ≥ 3`. -/
theorem complN_not_revolutionary {m n : Nat} (hm : m < n) (hn : 3 ≤ n) (H : SimpleGraph m) :
    ¬ IsRevolutionary (SimpleGraph.complN m n H) :=
  not_revolutionary_of_universal hn _ (SimpleGraph.complN_isUniversal H ⟨m, hm⟩ (Nat.le_refl m))

/-! ### Non-Prerefractive Orbits (All-Refraction 6-Cycles) -/

/-- A stone diagram is prerefractive iff the bridged edge `{a, b}` is a non-edge of `G`. -/
def IsPrerefractive {n : Nat} (G : SimpleGraph n) (s : State n) : Prop :=
  G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = false

/-- If 6 consecutive steps from `s` are all refractions (for `n ≥ 3`), then `s` returns to itself
in 6 steps with zero replica and stone displacement (a contractible 6-cycle). -/
theorem all_refract_six_cycle {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n) (s : State n)
    (h : ∀ t < 6, ¬ IsPrerefractive G (stepIter G t s)) :
    stepIter G 6 s = s ∧ (∀ v : Fin n, netReplica G s 6 v = 0) ∧ netStone G s 6 = 0 := by
  have hadj : ∀ t < 6,
      G.adj ((stepIter G t s).pos (stepIter G t s).stone)
            ((stepIter G t s).pos (shiftPos (stepIter G t s).stone (stepIter G t s).dir)) = true := by
    intro t ht
    have hnpr := h t ht
    unfold IsPrerefractive at hnpr
    cases hc : G.adj ((stepIter G t s).pos (stepIter G t s).stone)
        ((stepIter G t s).pos (shiftPos (stepIter G t s).stone (stepIter G t s).dir))
    · exact absurd hc hnpr
    · rfl
  let j := s.stone
  let k₁ := shiftPos j s.dir
  let k₂ := shiftPos j (!s.dir)
  have hjk₁ : k₁ ≠ j := shiftPos_ne_self (by omega) j s.dir
  have hjk₂ : k₂ ≠ j := shiftPos_ne_self (by omega) j (!s.dir)
  have hk₁k₂ : k₁ ≠ k₂ := by
    intro heq
    have h1 : shiftPos k₁ s.dir = shiftPos k₂ s.dir := congrArg (fun p => shiftPos p s.dir) heq
    have h2 : shiftPos k₂ s.dir = j := by
      dsimp only [k₂]
      have h3 : s.dir = !(!s.dir) := by simp
      conv => lhs; arg 2; rw [h3]
      exact shiftPos_inv j (!s.dir)
    rw [h2] at h1
    exact shiftPos_twice_ne_self hn j s.dir h1
  have hstep_r : ∀ (t : State n),
      G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir)) = true →
      refractStep G t = { t.swapPositions t.stone (shiftPos t.stone t.dir) with
        stone := t.stone, dir := !t.dir } := by
    intro t ht; unfold refractStep; simp [ht]
  have hs1 : stepIter G 1 s = { s.swapPositions j k₁ with stone := j, dir := !s.dir } :=
    hstep_r s (hadj 0 (by omega))
  have hs2 : stepIter G 2 s =
      { (stepIter G 1 s).swapPositions j k₂ with stone := j, dir := s.dir } := by
    rw [show (2 : Nat) = 1 + 1 from rfl, stepIter_succ_right, hstep_r _ (hadj 1 (by omega))]
    simp [hs1, k₂]
  have hs3 : stepIter G 3 s =
      { (stepIter G 2 s).swapPositions j k₁ with stone := j, dir := !s.dir } := by
    rw [show (3 : Nat) = 2 + 1 from rfl, stepIter_succ_right, hstep_r _ (hadj 2 (by omega))]
    simp [hs2, k₁]
  have hs4 : stepIter G 4 s =
      { (stepIter G 3 s).swapPositions j k₂ with stone := j, dir := s.dir } := by
    rw [show (4 : Nat) = 3 + 1 from rfl, stepIter_succ_right, hstep_r _ (hadj 3 (by omega))]
    simp [hs3, k₂]
  have hs5 : stepIter G 5 s =
      { (stepIter G 4 s).swapPositions j k₁ with stone := j, dir := !s.dir } := by
    rw [show (5 : Nat) = 4 + 1 from rfl, stepIter_succ_right, hstep_r _ (hadj 4 (by omega))]
    simp [hs4, k₁]
  have hs6 : stepIter G 6 s =
      { (stepIter G 5 s).swapPositions j k₂ with stone := j, dir := s.dir } := by
    rw [show (6 : Nat) = 5 + 1 from rfl, stepIter_succ_right, hstep_r _ (hadj 5 (by omega))]
    simp [hs5, k₂]
  have hpos1 : (stepIter G 1 s).pos = State.swapAt s.pos j k₁ := by rw [hs1]; rfl
  have hpos2 : (stepIter G 2 s).pos = State.swapAt (State.swapAt s.pos j k₁) j k₂ := by
    rw [hs2]; dsimp only [State.swapPositions]; rw [hpos1]
  have hpos3 : (stepIter G 3 s).pos = State.swapAt (stepIter G 2 s).pos j k₁ := by rw [hs3]; rfl
  have hpos4 : (stepIter G 4 s).pos = State.swapAt (stepIter G 3 s).pos j k₂ := by rw [hs4]; rfl
  have hpos5 : (stepIter G 5 s).pos = State.swapAt (stepIter G 4 s).pos j k₁ := by rw [hs5]; rfl
  have hpos6 : (stepIter G 6 s).pos = State.swapAt (stepIter G 5 s).pos j k₂ := by rw [hs6]; rfl
  refine ⟨?_, ?_, ?_⟩
  · apply State.ext
    · rw [hpos6, hpos5, hpos4, hpos3, hpos2]
      funext p
      unfold State.swapAt
      by_cases hpj : p = j
      · subst hpj; simp [hjk₁, hjk₂, hk₁k₂, Ne.symm hk₁k₂]
      · by_cases hpk1 : p = k₁
        · subst hpk1; simp [hjk₁, hjk₂, hk₁k₂, Ne.symm hk₁k₂]
        · by_cases hpk2 : p = k₂
          · subst hpk2; simp [hjk₁, hjk₂, hk₁k₂, Ne.symm hk₁k₂]
          · simp [hpj, hpk1, hpk2]
    · rw [hs6]
    · rw [hs6]
  · intro v
    have hnet : netReplica G s 6 v =
        replicaDelta (stepIter G 0 s) v + replicaDelta (stepIter G 1 s) v +
        replicaDelta (stepIter G 2 s) v + replicaDelta (stepIter G 3 s) v +
        replicaDelta (stepIter G 4 s) v + replicaDelta (stepIter G 5 s) v := by
      simp only [netReplica, stepIter_zero, stepIter_succ]; omega
    rw [hnet]
    have hp1j : (stepIter G 1 s).pos j = s.pos k₁ := by rw [hpos1]; simp [State.swapAt]
    have hp1k2 : (stepIter G 1 s).pos k₂ = s.pos k₂ := by
      rw [hpos1]; simp [State.swapAt, hjk₂, Ne.symm hk₁k₂]
    have hp2j : (stepIter G 2 s).pos j = s.pos k₂ := by
      rw [hpos2]; simp [State.swapAt, hjk₂, Ne.symm hk₁k₂]
    have hp2k1 : (stepIter G 2 s).pos k₁ = s.pos j := by
      rw [hpos2]; simp [State.swapAt, hjk₁, hk₁k₂]
    have hp3j : (stepIter G 3 s).pos j = s.pos j := by
      rw [hpos3, hpos2]; simp [State.swapAt, hjk₁, hk₁k₂]
    have hp3k2 : (stepIter G 3 s).pos k₂ = s.pos k₁ := by
      rw [hpos3, hpos2]; simp [State.swapAt, hjk₂, Ne.symm hk₁k₂]
    have hp4j : (stepIter G 4 s).pos j = s.pos k₁ := by
      rw [hpos4, hpos3, hpos2]; simp [State.swapAt, hjk₂, Ne.symm hk₁k₂]
    have hp4k1 : (stepIter G 4 s).pos k₁ = s.pos k₂ := by
      rw [hpos4, hpos3, hpos2]; simp [State.swapAt, hjk₁, hjk₂, hk₁k₂, Ne.symm hk₁k₂]
    have hp5j : (stepIter G 5 s).pos j = s.pos k₂ := by
      rw [hpos5, hpos4, hpos3, hpos2]; simp [State.swapAt, hjk₁, hjk₂, hk₁k₂, Ne.symm hk₁k₂]
    have hp5k2 : (stepIter G 5 s).pos k₂ = s.pos j := by
      rw [hpos5, hpos4, hpos3, hpos2]; simp [State.swapAt, hjk₁, hjk₂, hk₁k₂, Ne.symm hk₁k₂]
    have hd0 : replicaDelta (stepIter G 0 s) v =
        if v = s.pos j then dirSign s.dir else if v = s.pos k₁ then -dirSign s.dir else 0 := rfl
    have hd1 : replicaDelta (stepIter G 1 s) v =
        if v = s.pos k₁ then -dirSign s.dir else if v = s.pos k₂ then dirSign s.dir else 0 := by
      unfold replicaDelta
      have hst : (stepIter G 1 s).stone = j := by rw [hs1]
      have hdi : (stepIter G 1 s).dir = !s.dir := by rw [hs1]
      rw [hst, hdi, show shiftPos j (!s.dir) = k₂ from rfl, hp1j, hp1k2, dirSign_not]; simp
    have hd2 : replicaDelta (stepIter G 2 s) v =
        if v = s.pos k₂ then dirSign s.dir else if v = s.pos j then -dirSign s.dir else 0 := by
      unfold replicaDelta
      have hst : (stepIter G 2 s).stone = j := by rw [hs2]
      have hdi : (stepIter G 2 s).dir = s.dir := by rw [hs2]
      rw [hst, hdi, show shiftPos j s.dir = k₁ from rfl, hp2j, hp2k1]
    have hd3 : replicaDelta (stepIter G 3 s) v =
        if v = s.pos j then -dirSign s.dir else if v = s.pos k₁ then dirSign s.dir else 0 := by
      unfold replicaDelta
      have hst : (stepIter G 3 s).stone = j := by rw [hs3]
      have hdi : (stepIter G 3 s).dir = !s.dir := by rw [hs3]
      rw [hst, hdi, show shiftPos j (!s.dir) = k₂ from rfl, hp3j, hp3k2, dirSign_not]; simp
    have hd4 : replicaDelta (stepIter G 4 s) v =
        if v = s.pos k₁ then dirSign s.dir else if v = s.pos k₂ then -dirSign s.dir else 0 := by
      unfold replicaDelta
      have hst : (stepIter G 4 s).stone = j := by rw [hs4]
      have hdi : (stepIter G 4 s).dir = s.dir := by rw [hs4]
      rw [hst, hdi, show shiftPos j s.dir = k₁ from rfl, hp4j, hp4k1]
    have hd5 : replicaDelta (stepIter G 5 s) v =
        if v = s.pos k₂ then -dirSign s.dir else if v = s.pos j then dirSign s.dir else 0 := by
      unfold replicaDelta
      have hst : (stepIter G 5 s).stone = j := by rw [hs5]
      have hdi : (stepIter G 5 s).dir = !s.dir := by rw [hs5]
      rw [hst, hdi, show shiftPos j (!s.dir) = k₂ from rfl, hp5j, hp5k2, dirSign_not]; simp
    rw [hd0, hd1, hd2, hd3, hd4, hd5]
    by_cases hvj : v = s.pos j <;> by_cases hvk1 : v = s.pos k₁ <;> by_cases hvk2 : v = s.pos k₂ <;>
      simp [hvj, hvk1, hvk2] <;> omega
  · have hnet : netStone G s 6 =
        stoneDelta G (stepIter G 0 s) + stoneDelta G (stepIter G 1 s) +
        stoneDelta G (stepIter G 2 s) + stoneDelta G (stepIter G 3 s) +
        stoneDelta G (stepIter G 4 s) + stoneDelta G (stepIter G 5 s) := by
      simp only [netStone, stepIter_zero, stepIter_succ]; omega
    rw [hnet]
    have hsd : ∀ t < 6, stoneDelta G (stepIter G t s) = 0 := by
      intro t ht; unfold stoneDelta; simp [hadj t ht]
    rw [hsd 0 (by omega), hsd 1 (by omega), hsd 2 (by omega),
        hsd 3 (by omega), hsd 4 (by omega), hsd 5 (by omega)]
    rfl

/-! ### Theorem 2: Universal-Pair Insertion / Parity Monotonicity -/

namespace PairLift

/-- Embed `Fin n` into `Fin (n + 2)`. -/
def embed {n : Nat} (v : Fin n) : Fin (n + 2) := ⟨v.val, by omega⟩

/-- First adjoined universal vertex `x₁ = n`. -/
def x1 (n : Nat) : Fin (n + 2) := ⟨n, by omega⟩

/-- Second adjoined universal vertex `x₂ = n + 1`. -/
def x2 (n : Nat) : Fin (n + 2) := ⟨n + 1, by omega⟩

theorem embed_inj {n : Nat} {u v : Fin n} (h : embed u = embed v) : u = v :=
  Fin.ext (by simpa [embed] using congrArg Fin.val h)

theorem embed_ne_x1 {n : Nat} (v : Fin n) : embed v ≠ x1 n := by
  intro h; have := congrArg Fin.val h; simp [embed, x1] at this; omega

theorem embed_ne_x2 {n : Nat} (v : Fin n) : embed v ≠ x2 n := by
  intro h; have := congrArg Fin.val h; simp [embed, x2] at this; omega

theorem x1_ne_x2 (n : Nat) : x1 n ≠ x2 n := by
  intro h; have := congrArg Fin.val h; simp [x1, x2] at this

theorem joinK2_adj_embed {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    (SimpleGraph.joinK2 G).adj (embed u) (embed v) = G.adj u v := by
  unfold SimpleGraph.joinK2 embed
  by_cases huv : u = v
  · subst huv; simp [G.loopless]
  · have hne : (⟨u.val, by omega⟩ : Fin (n + 2)) ≠ ⟨v.val, by omega⟩ := fun h =>
      huv (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hne, u.isLt, v.isLt]

/-- Clockwise rank of position `p` starting immediately after `x₂` in `s'`. -/
def rank {n : Nat} (s' : State (n + 2)) (p : Fin (n + 2)) : Nat :=
  cyclicDist (shiftPos (s'.inv (x2 n)) true) p

/-- Invariant relating a prerefractive state `s` of `G` and its lifted state `s'` of `joinK2 G`. -/
structure Rel {n : Nat} (G : SimpleGraph n) (s : State n) (s' : State (n + 2)) : Prop where
  prerefr : IsPrerefractive G s
  pair_adj : s'.inv (x2 n) = shiftPos (s'.inv (x1 n)) true
  dir_eq : s'.dir = s.dir
  stone_eq : s'.pos s'.stone = embed (s.pos s.stone)
  next_eq : s'.pos (shiftPos s'.stone s'.dir) = embed (s.pos (shiftPos s.stone s.dir))
  order : ∃ c : Nat, c < n ∧ ∀ v : Fin n,
    rank s' (s'.inv (embed v)) = ((s.inv v).val + c) % n

/-- Construct the canonical initial lift `s'` of any prerefractive state `s` of `G`. -/
def initLift {n : Nat} (hn : 2 ≤ n) (s : State n) : State (n + 2) :=
  let base : Nat := if s.dir then s.stone.val else (shiftPos s.stone false).val
  have hbase : base < n := by
    dsimp only [base]; cases s.dir
    · exact (shiftPos s.stone false).isLt
    · exact s.stone.isLt
  let posFn : Fin (n + 2) → Fin (n + 2) := fun k =>
    if hk : k.val < n then embed (s.pos ⟨(k.val + base) % n, Nat.mod_lt _ (by omega)⟩)
    else if k.val = n then x1 n
    else x2 n
  let invFn : Fin (n + 2) → Fin (n + 2) := fun v =>
    if hv : v.val < n then
      ⟨((s.inv ⟨v.val, hv⟩).val + n - base) % n, by
        have := Nat.mod_lt ((s.inv ⟨v.val, hv⟩).val + n - base) (by omega : 0 < n); omega⟩
    else if v.val = n then ⟨n, by omega⟩
    else ⟨n + 1, by omega⟩
  { pos := posFn
    inv := invFn
    left_inv := fun k => by
      dsimp only [posFn, invFn]
      by_cases hk : k.val < n
      · simp only [hk, ↓reduceDIte, embed]
        have hlt : (s.pos ⟨(k.val + base) % n, Nat.mod_lt _ (by omega)⟩).val < n :=
          (s.pos _).isLt
        simp only [hlt, ↓reduceDIte, s.left_inv]
        apply Fin.ext; dsimp only
        by_cases hsum : k.val + base < n
        · rw [Nat.mod_eq_of_lt hsum]
          have h1 : k.val + base + n - base = k.val + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have h1 : k.val + base = n + (k.val + base - n) := by omega
          have hlt2 : k.val + base - n < n := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
          have h2 : k.val + base - n + n - base = k.val := by omega
          rw [h2, Nat.mod_eq_of_lt hk]
      · by_cases hkn : k.val = n
        · simp only [hkn, ↓reduceIte, x1]
          have hnot : ¬ (n < n) := by omega
          simp only [hnot, ↓reduceDIte, ↓reduceIte]
          exact Fin.ext hkn.symm
        · have hk1 : k.val = n + 1 := by omega
          simp only [hk, ↓reduceDIte, hkn, ↓reduceIte, x2]
          have hnot1 : ¬ (n + 1 < n) := by omega
          have hnot2 : ¬ (n + 1 = n) := by omega
          simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
          exact Fin.ext hk1.symm
    right_inv := fun v => by
      dsimp only [posFn, invFn]
      by_cases hv : v.val < n
      · simp only [hv, ↓reduceDIte]
        have hmodlt : ((s.inv ⟨v.val, hv⟩).val + n - base) % n < n := Nat.mod_lt _ (by omega)
        simp only [hmodlt, ↓reduceDIte]
        apply Fin.ext; simp only [embed]
        have hidx : ((((s.inv ⟨v.val, hv⟩).val + n - base) % n + base) % n) =
            (s.inv ⟨v.val, hv⟩).val := by
          have hlt := (s.inv ⟨v.val, hv⟩).isLt
          by_cases hle : base ≤ (s.inv ⟨v.val, hv⟩).val
          · have h1 : (s.inv ⟨v.val, hv⟩).val + n - base = n + ((s.inv ⟨v.val, hv⟩).val - base) := by omega
            have hlt2 : (s.inv ⟨v.val, hv⟩).val - base < n := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
            have h2 : (s.inv ⟨v.val, hv⟩).val - base + base = (s.inv ⟨v.val, hv⟩).val := by omega
            rw [h2, Nat.mod_eq_of_lt hlt]
          · have hlt2 : (s.inv ⟨v.val, hv⟩).val + n - base < n := by omega
            rw [Nat.mod_eq_of_lt hlt2]
            have h1 : (s.inv ⟨v.val, hv⟩).val + n - base + base = (s.inv ⟨v.val, hv⟩).val + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have hfin : (⟨(((s.inv ⟨v.val, hv⟩).val + n - base) % n + base) % n,
            Nat.mod_lt _ (by omega)⟩ : Fin n) = s.inv ⟨v.val, hv⟩ := Fin.ext hidx
        rw [hfin, s.right_inv]
      · by_cases hvn : v.val = n
        · simp only [hvn, ↓reduceIte, x1]
          have hnot : ¬ (n < n) := by omega
          simp only [hnot, ↓reduceDIte, ↓reduceIte]
          exact Fin.ext hvn.symm
        · have hv1 : v.val = n + 1 := by omega
          simp only [hv, ↓reduceDIte, hvn, ↓reduceIte, x2]
          have hnot1 : ¬ (n + 1 < n) := by omega
          have hnot2 : ¬ (n + 1 = n) := by omega
          simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
          exact Fin.ext hv1.symm
    stone := if s.dir then ⟨0, by omega⟩ else ⟨1, by omega⟩
    dir := s.dir }

theorem initLift_rel {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) {s : State n}
    (hs : IsPrerefractive G s) : Rel G s (initLift hn s) := by
  have hinv_x1 : (initLift hn s).inv (x1 n) = ⟨n, by omega⟩ := by
    simp [initLift, x1]
  have hinv_x2 : (initLift hn s).inv (x2 n) = ⟨n + 1, by omega⟩ := by
    unfold initLift x2
    dsimp only
    have hnot1 : ¬ (n + 1 < n) := by omega
    simp [hnot1]
  have hsh_x1 : shiftPos (⟨n, by omega⟩ : Fin (n + 2)) true = ⟨n + 1, by omega⟩ := by
    apply Fin.ext; simp [shiftPos_true_val, Nat.mod_eq_of_lt (by omega : n + 1 < n + 2)]
  have hsh_x2 : shiftPos (⟨n + 1, by omega⟩ : Fin (n + 2)) true = ⟨0, by omega⟩ := by
    apply Fin.ext; simp [shiftPos_true_val]
  refine ⟨hs, ?_, rfl, ?_, ?_, ?_⟩
  · rw [hinv_x1, hinv_x2, hsh_x1]
  · cases hd : s.dir
    · have hst_eq : (initLift hn s).stone = ⟨1, by omega⟩ := by simp [initLift, hd]
      rw [hst_eq]
      unfold initLift
      simp only [hd, Bool.false_eq_true, ↓reduceIte, show (1 : Nat) < n from by omega, ↓reduceDIte]
      congr 1; congr 1
      apply Fin.ext; simp only [shiftPos_false_val]
      have hs_lt := s.stone.isLt
      by_cases h0 : s.stone.val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have : 1 + (n - 1) = n := by omega
        rw [this, Nat.mod_self]
      · have h1 : s.stone.val + n - 1 = n + (s.stone.val - 1) := by omega
        have hlt2 : s.stone.val - 1 < n := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        have h2 : 1 + (s.stone.val - 1) = s.stone.val := by omega
        rw [h2, Nat.mod_eq_of_lt hs_lt]
    · have hst_eq : (initLift hn s).stone = ⟨0, by omega⟩ := by simp [initLift, hd]
      rw [hst_eq]
      unfold initLift
      simp only [hd, ↓reduceIte, show (0 : Nat) < n from by omega, ↓reduceDIte]
      congr 1; congr 1
      apply Fin.ext; simp [Nat.mod_eq_of_lt s.stone.isLt]
  · cases hd : s.dir
    · have hst_eq : (initLift hn s).stone = ⟨1, by omega⟩ := by simp [initLift, hd]
      have hdir_eq : (initLift hn s).dir = false := by simp [initLift, hd]
      rw [hst_eq, hdir_eq]
      have hsh : shiftPos (⟨1, by omega⟩ : Fin (n + 2)) false = ⟨0, by omega⟩ := by
        apply Fin.ext; simp only [shiftPos_false_val]
        have : 1 + (n + 2) - 1 = n + 2 := by omega
        rw [this, Nat.mod_self]
      rw [hsh]
      unfold initLift
      simp only [hd, Bool.false_eq_true, ↓reduceIte, show (0 : Nat) < n from by omega, ↓reduceDIte]
      congr 1; congr 1
      apply Fin.ext; simp [Nat.mod_eq_of_lt (shiftPos s.stone false).isLt]
    · have hst_eq : (initLift hn s).stone = ⟨0, by omega⟩ := by simp [initLift, hd]
      have hdir_eq : (initLift hn s).dir = true := by simp [initLift, hd]
      rw [hst_eq, hdir_eq]
      have hsh : shiftPos (⟨0, by omega⟩ : Fin (n + 2)) true = ⟨1, by omega⟩ := by
        apply Fin.ext; simp [shiftPos_true_val, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      rw [hsh]
      unfold initLift
      simp only [hd, ↓reduceIte, show (1 : Nat) < n from by omega, ↓reduceDIte]
      congr 1; congr 1
      apply Fin.ext; simp only [shiftPos_true_val]; rw [Nat.add_comm]
  · let base : Nat := if s.dir then s.stone.val else (shiftPos s.stone false).val
    have hbase : base < n := by
      dsimp only [base]; cases s.dir
      · exact (shiftPos s.stone false).isLt
      · exact s.stone.isLt
    refine ⟨(n - base) % n, Nat.mod_lt _ (by omega), fun v => ?_⟩
    unfold rank
    rw [hinv_x2, hsh_x2]
    have hinv_v : (initLift hn s).inv (embed v) =
        ⟨((s.inv v).val + n - base) % n, by
          have := Nat.mod_lt ((s.inv v).val + n - base) (by omega : 0 < n); omega⟩ := by
      simp [initLift, embed, v.isLt, base]
    rw [hinv_v]
    unfold cyclicDist
    dsimp only
    have hmodlt : ((s.inv v).val + n - base) % n < n := Nat.mod_lt _ (by omega)
    have h1 : ((s.inv v).val + n - base) % n + (n + 2) - 0 =
        ((s.inv v).val + n - base) % n + (n + 2) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : ((s.inv v).val + (n - base) % n) % n = ((s.inv v).val + n - base) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    exact h2.symm

theorem rank_x1 {n : Nat} {G : SimpleGraph n} {s : State n} {s' : State (n + 2)}
    (h : Rel G s s') : rank s' (s'.inv (x1 n)) = n := by
  unfold rank
  rw [h.pair_adj, cyclicDist_shiftPos_left_true, cyclicDist_shiftPos_left_true,
      (cyclicDist_eq_zero_iff _ _).mpr rfl]
  have h1 : (0 + (n + 2) - 1) % (n + 2) = n + 1 := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1]
  have h2 : (n + 1 + (n + 2) - 1) % (n + 2) = n := by
    have : n + 1 + (n + 2) - 1 = (n + 2) + n := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  exact h2

theorem rank_x2 {n : Nat} {G : SimpleGraph n} {s : State n} {s' : State (n + 2)}
    (_h : Rel G s s') : rank s' (s'.inv (x2 n)) = n + 1 := by
  unfold rank
  rw [cyclicDist_shiftPos_left_true, (cyclicDist_eq_zero_iff _ _).mpr rfl]
  rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

theorem rank_embed_lt {n : Nat} {G : SimpleGraph n} {s : State n} {s' : State (n + 2)}
    (h : Rel G s s') (v : Fin n) : rank s' (s'.inv (embed v)) < n := by
  rcases h.order with ⟨c, _, hc⟩
  rw [hc v]
  exact Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)

/-- Single local step lemma: when a step of `joinK2 G` involves only embedded vertices of `G`,
it leaves `x1, x2` untouched, preserves the cyclic rank order, and changes `rank` by `replicaDelta`. -/
private theorem step_local {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    (t : State n) (t' : State (n + 2))
    (hdir : t'.dir = t.dir)
    (hst : t'.pos t'.stone = embed (t.pos t.stone))
    (hnxt : t'.pos (shiftPos t'.stone t'.dir) = embed (t.pos (shiftPos t.stone t.dir)))
    (hord : ∃ c : Nat, c < n ∧ ∀ z : Fin n, rank t' (t'.inv (embed z)) = ((t.inv z).val + c) % n) :
    let G2 := SimpleGraph.joinK2 G
    (refractStep G2 t').inv (x1 n) = t'.inv (x1 n) ∧
    (refractStep G2 t').inv (x2 n) = t'.inv (x2 n) ∧
    (refractStep G2 t').dir = (refractStep G t).dir ∧
    (refractStep G2 t').pos (refractStep G2 t').stone =
      embed ((refractStep G t).pos (refractStep G t).stone) ∧
    (refractStep G2 t').stone =
      (if G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir)) then t'.stone
       else shiftPos t'.stone t'.dir) ∧
    replicaDelta t' (x1 n) = 0 ∧
    (∀ z : Fin n, replicaDelta t' (embed z) = replicaDelta t z) ∧
    stoneDelta G2 t' = stoneDelta G t ∧
    (∀ z : Fin n,
      (rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) : Int) -
      (rank t' (t'.inv (embed z)) : Int) = replicaDelta t z) ∧
    ((rank (refractStep G2 t') (refractStep G2 t').stone : Int) -
     (rank t' t'.stone : Int) = stoneDelta G t) ∧
    (∃ c : Nat, c < n ∧ ∀ z : Fin n,
      rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) =
        (((refractStep G t).inv z).val + c) % n) := by
  intro G2
  have hne1a : x1 n ≠ t'.pos t'.stone := by rw [hst]; exact (embed_ne_x1 _).symm
  have hne1b : x1 n ≠ t'.pos (shiftPos t'.stone t'.dir) := by rw [hnxt]; exact (embed_ne_x1 _).symm
  have hne2a : x2 n ≠ t'.pos t'.stone := by rw [hst]; exact (embed_ne_x2 _).symm
  have hne2b : x2 n ≠ t'.pos (shiftPos t'.stone t'.dir) := by rw [hnxt]; exact (embed_ne_x2 _).symm
  have hadj_eq : G2.adj (t'.pos t'.stone) (t'.pos (shiftPos t'.stone t'.dir)) =
      G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir)) := by
    rw [hst, hnxt, joinK2_adj_embed]
  have hx1' : (refractStep G2 t').inv (x1 n) = t'.inv (x1 n) := by
    rw [refractStep_inv_eq]; simp [State.swapVal, hne1a, hne1b]
  have hx2' : (refractStep G2 t').inv (x2 n) = t'.inv (x2 n) := by
    rw [refractStep_inv_eq]; simp [State.swapVal, hne2a, hne2b]
  have hrank_eq : ∀ p, rank (refractStep G2 t') p = rank t' p := by
    intro p; unfold rank; rw [hx2']
  have hdir' : (refractStep G2 t').dir = (refractStep G t).dir := by
    cases ha : G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir))
    · have ha2 : G2.adj (t'.pos t'.stone) (t'.pos (shiftPos t'.stone t'.dir)) = false := by
        rw [hadj_eq, ha]
      rw [refractStep_dir_of_false G2 t' ha2, refractStep_dir_of_false G t ha, hdir]
    · have ha2 : G2.adj (t'.pos t'.stone) (t'.pos (shiftPos t'.stone t'.dir)) = true := by
        rw [hadj_eq, ha]
      rw [refractStep_dir_of_true G2 t' ha2, refractStep_dir_of_true G t ha, hdir]
  have hstone' : (refractStep G2 t').stone =
      if G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir)) then t'.stone
      else shiftPos t'.stone t'.dir := by
    cases ha : G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir))
    · have ha2 : G2.adj (t'.pos t'.stone) (t'.pos (shiftPos t'.stone t'.dir)) = false := by
        rw [hadj_eq, ha]
      rw [refractStep_stone_of_false G2 t' ha2]; simp
    · have ha2 : G2.adj (t'.pos t'.stone) (t'.pos (shiftPos t'.stone t'.dir)) = true := by
        rw [hadj_eq, ha]
      rw [refractStep_stone_of_true G2 t' ha2]; simp
  have hpos_st' : (refractStep G2 t').pos (refractStep G2 t').stone =
      embed ((refractStep G t).pos (refractStep G t).stone) := by
    rw [refractStep_pos, refractStep_pos]
    have hne_st : shiftPos t.stone t.dir ≠ t.stone := shiftPos_ne_self (by omega) t.stone t.dir
    have hne_st' : shiftPos t'.stone t'.dir ≠ t'.stone := shiftPos_ne_self (by omega) t'.stone t'.dir
    cases ha : G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir))
    · have ha2 : G2.adj (t'.pos t'.stone) (t'.pos (shiftPos t'.stone t'.dir)) = false := by
        rw [hadj_eq, ha]
      rw [refractStep_stone_of_false G2 t' ha2, refractStep_stone_of_false G t ha]
      simp [State.swapAt, hne_st, hne_st', hst]
    · have ha2 : G2.adj (t'.pos t'.stone) (t'.pos (shiftPos t'.stone t'.dir)) = true := by
        rw [hadj_eq, ha]
      rw [refractStep_stone_of_true G2 t' ha2, refractStep_stone_of_true G t ha]
      simp [State.swapAt, hnxt]
  have hrep_x1 : replicaDelta t' (x1 n) = 0 := by
    unfold replicaDelta; simp [hne1a, hne1b]
  have hrep_z : ∀ z : Fin n, replicaDelta t' (embed z) = replicaDelta t z := by
    intro z; unfold replicaDelta; rw [hst, hnxt, hdir]
    by_cases h1 : z = t.pos t.stone
    · subst h1; simp
    · have h1' : embed z ≠ embed (t.pos t.stone) := fun he => h1 (embed_inj he)
      by_cases h2 : z = t.pos (shiftPos t.stone t.dir)
      · subst h2; simp [h1, h1']
      · have h2' : embed z ≠ embed (t.pos (shiftPos t.stone t.dir)) := fun he => h2 (embed_inj he)
        simp [h1, h1', h2, h2']
  have hst_d : stoneDelta G2 t' = stoneDelta G t := by
    unfold stoneDelta; dsimp only; rw [hadj_eq, hdir]
  rcases hord with ⟨c, hc_lt, hc⟩
  have hr_a_lt : rank t' t'.stone < n := by
    have : t'.stone = t'.inv (embed (t.pos t.stone)) := by rw [← hst, t'.left_inv]
    rw [this, hc]; exact Nat.mod_lt _ (by omega)
  have hr_b_lt : rank t' (shiftPos t'.stone t'.dir) < n := by
    have : shiftPos t'.stone t'.dir = t'.inv (embed (t.pos (shiftPos t.stone t.dir))) := by
      rw [← hnxt, t'.left_inv]
    rw [this, hc]; exact Nat.mod_lt _ (by omega)
  have hr_diff : (rank t' (shiftPos t'.stone t'.dir) : Int) - (rank t' t'.stone : Int) =
      dirSign t.dir := by
    rw [hdir] at hr_b_lt ⊢
    cases hdt : t.dir
    · rw [hdt] at hr_b_lt
      have h1 : rank t' (shiftPos t'.stone false) = (rank t' t'.stone + (n + 2) - 1) % (n + 2) :=
        cyclicDist_shiftPos_right_false _ _
      rw [h1] at hr_b_lt ⊢
      by_cases h0 : rank t' t'.stone = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hr_b_lt; omega
      · have h2 : rank t' t'.stone + (n + 2) - 1 = (n + 2) + (rank t' t'.stone - 1) := by omega
        have hlt2 : rank t' t'.stone - 1 < n + 2 := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        simp [dirSign]; omega
    · rw [hdt] at hr_b_lt
      have h1 : rank t' (shiftPos t'.stone true) = (rank t' t'.stone + 1) % (n + 2) :=
        cyclicDist_shiftPos_right_true _ _
      rw [h1, Nat.mod_eq_of_lt (by omega)]
      simp [dirSign]; omega
  have hrank_z : ∀ z : Fin n,
      (rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) : Int) -
      (rank t' (t'.inv (embed z)) : Int) = replicaDelta t z := by
    intro z
    rw [hrank_eq, refractStep_inv_eq]
    unfold State.swapVal replicaDelta
    dsimp only
    by_cases hza : z = t.pos t.stone
    · subst hza
      simp only [↓reduceIte, hst, t'.left_inv]
      rw [← hst, t'.left_inv]
      exact hr_diff
    · have hza' : embed z ≠ t'.pos t'.stone := by rw [hst]; intro he; exact hza (embed_inj he)
      by_cases hzb : z = t.pos (shiftPos t.stone t.dir)
      · subst hzb
        simp only [hza, hza', ↓reduceIte, hnxt, t'.left_inv]
        rw [← hnxt, t'.left_inv]
        omega
      · have hzb' : embed z ≠ t'.pos (shiftPos t'.stone t'.dir) := by
          rw [hnxt]; intro he; exact hzb (embed_inj he)
        simp [hza, hza', hzb, hzb']
  have hrank_st : (rank (refractStep G2 t') (refractStep G2 t').stone : Int) -
      (rank t' t'.stone : Int) = stoneDelta G t := by
    rw [hrank_eq, hstone']
    unfold stoneDelta
    by_cases ha : G.adj (t.pos t.stone) (t.pos (shiftPos t.stone t.dir)) = true
    · simp [ha]
    · simp [ha]; exact hr_diff
  have hord' : ∃ c : Nat, c < n ∧ ∀ z : Fin n,
      rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) =
        (((refractStep G t).inv z).val + c) % n := by
    refine ⟨c, hc_lt, fun z => ?_⟩
    have hrz := hrank_z z
    have hrz_old := hc z
    have hinv_mod := inv_refractStep_mod (by omega) G t z
    have hlt_new : rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) < n := by
      rw [hrank_eq, refractStep_inv_eq]; unfold State.swapVal
      by_cases h1 : embed z = t'.pos t'.stone
      · simp [h1, t'.left_inv, hr_b_lt]
      · by_cases h2 : embed z = t'.pos (shiftPos t'.stone t'.dir)
        · have hba' : t'.pos (shiftPos t'.stone t'.dir) ≠ t'.pos t'.stone := by
            rw [← h2]; exact h1
          simp [h2, hba', t'.left_inv, hr_a_lt]
        · simp [h1, h2, hc z, Nat.mod_lt _ (by omega : 0 < n)]
    have h1 : (((rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) : Nat) : Int)) % (n : Int) =
        ((((t.inv z).val : Int) + replicaDelta t z) + (c : Int)) % (n : Int) := by
      have heq : ((rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) : Nat) : Int) =
          ((rank t' (t'.inv (embed z)) : Nat) : Int) + replicaDelta t z := by omega
      rw [heq, hrz_old]
      have hmod1 : ((((t.inv z).val + c) % n : Nat) : Int) % (n : Int) =
          (((t.inv z).val : Int) + (c : Int)) % (n : Int) := by
        have hlt_m : ((t.inv z).val + c) % n < n := Nat.mod_lt _ (by omega)
        rw [Int.emod_eq_of_lt (by omega) (by omega), Int.natCast_emod, Int.natCast_add]
      rw [Int.add_emod, hmod1]
      have h2 : ((((t.inv z).val : Int) + (c : Int)) % (n : Int) + replicaDelta t z % (n : Int)) % (n : Int) =
          ((((t.inv z).val : Int) + (c : Int)) + replicaDelta t z) % (n : Int) := by
        rw [← Int.add_emod]
      rw [h2]; congr 1; omega
    have h2 : ((((t.inv z).val : Int) + replicaDelta t z) + (c : Int)) % (n : Int) =
        ((((refractStep G t).inv z).val + c) % n : Nat) := by
      rw [Int.add_emod, hinv_mod]
      have hc_eq : (c : Int) % (n : Int) = (c : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hc_eq, Int.natCast_emod, Int.natCast_add]
    have h3 : ((rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) : Nat) : Int) % (n : Int) =
        rank (refractStep G2 t') ((refractStep G2 t').inv (embed z)) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega
  exact ⟨hx1', hx2', hdir', hpos_st', hstone', hrep_x1, hrep_z, hst_d, hrank_z, hrank_st, hord'⟩

private theorem sub_add_sub {a b c d e : Int} (h1 : b - a = d) (h2 : c - b = e) :
    c - a = d + e := by omega

private theorem sub_add_sub3 {a b c d e f g : Int}
    (h1 : b - a = e) (h2 : c - b = f) (h3 : d - c = g) :
    d - a = e + (f + g) := by omega

private theorem arith_local {n b : Int} :
    n * b - (n + 2) * b + 2 * b + 2 * 0 = 0 := by rw [Int.add_mul]; omega

/-- Case B of `macro_step`: when the next vertex `s'.pos p2` is in `V(G)`, both `G` and `joinK2 G`
execute the exact same 1-, 2-, or 3-step macro-step. -/
private theorem macro_step_local {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (h : Rel G s s')
    (hp2_lt : (s'.pos (shiftPos (shiftPos s'.stone s.dir) s.dir)).val < n) :
    ∃ (k' k : Nat), 0 < k' ∧
      Rel G (stepIter G k s) (stepIter (SimpleGraph.joinK2 G) k' s') ∧
      (k = 0 → netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = -2 * dirSign s.dir) ∧
      (∀ z : Fin n,
        (n : Int) * netReplica (SimpleGraph.joinK2 G) s' k' (embed z) -
        ((n : Int) + 2) * netReplica G s k z +
        2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' s')
               ((stepIter (SimpleGraph.joinK2 G) k' s').inv (embed z)) : Int) -
             (rank s' (s'.inv (embed z)) : Int)) +
        2 * netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = 0) ∧
      ((n : Int) * netStone (SimpleGraph.joinK2 G) s' k' -
       ((n : Int) + 2) * netStone G s k +
       2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' s')
              (stepIter (SimpleGraph.joinK2 G) k' s').stone : Int) -
            (rank s' s'.stone : Int)) +
       2 * netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = 0) := by
  let G2 := SimpleGraph.joinK2 G
  let j := s'.stone
  let d := s.dir
  have hd' : s'.dir = d := h.dir_eq
  let p1 := shiftPos j d
  let p2 := shiftPos p1 d
  let u := s.pos s.stone
  let v := s.pos (shiftPos s.stone d)
  let w : Fin n := ⟨(s'.pos p2).val, hp2_lt⟩
  have hu' : s'.pos j = embed u := h.stone_eq
  have hv' : s'.pos p1 = embed v := by
    have h1 := h.next_eq; rw [hd'] at h1; exact h1
  have hw' : s'.pos p2 = embed w := Fin.ext rfl
  have huv_adj : G.adj u v = false := h.prerefr
  have huv_adj2 : G2.adj (embed u) (embed v) = false := by
    rw [joinK2_adj_embed]; exact huv_adj
  have hw_eq : w = s.pos (shiftPos (shiftPos s.stone d) d) := by
    rcases h.order with ⟨c, hc_lt, hc⟩
    have hp1_inv : s'.inv (embed v) = p1 := by rw [← hv', s'.left_inv]
    have hp2_inv : s'.inv (embed w) = p2 := by rw [← hw', s'.left_inv]
    have hr_v : rank s' p1 = ((s.inv v).val + c) % n := by rw [← hp1_inv]; exact hc v
    have hr_w : rank s' p2 = ((s.inv w).val + c) % n := by rw [← hp2_inv]; exact hc w
    have hr_v_lt : rank s' p1 < n := by rw [← hp1_inv]; exact rank_embed_lt h v
    have hr_w_lt : rank s' p2 < n := by rw [← hp2_inv]; exact rank_embed_lt h w
    have hinv_v : s.inv v = shiftPos s.stone d := s.left_inv _
    apply s.inv_inj
    rw [s.left_inv]
    apply Fin.ext
    cases hd : d
    · have hp2_f : p2 = shiftPos p1 false := by simp [p2, hd]
      have h1 : rank s' p2 = (rank s' p1 + (n + 2) - 1) % (n + 2) := by
        rw [hp2_f]; exact cyclicDist_shiftPos_right_false _ _
      have hpos_rv : 0 < rank s' p1 :=
        Classical.byContradiction fun h0 => by
          have hz : rank s' p1 = 0 := by omega
          rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
      have h2 : rank s' p1 + (n + 2) - 1 = (n + 2) + (rank s' p1 - 1) := by omega
      have hlt_sub : rank s' p1 - 1 < n + 2 := by omega
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_sub] at h1
      rw [hr_v, hr_w, hinv_v, hd] at h1
      change (s.inv w).val = ((shiftPos s.stone false).val + n - 1) % n
      have hlt_w := (s.inv w).isLt
      have hlt_v := (shiftPos s.stone false).isLt
      have hmod_nat : ∀ x < n, (x + c) % n = if x + c < n then x + c else x + c - n := by
        intro x hx
        by_cases hlt : x + c < n
        · simp [hlt, Nat.mod_eq_of_lt hlt]
        · simp only [hlt, ↓reduceIte]
          have ha : x + c = n + (x + c - n) := by omega
          have hb : x + c - n < n := by omega
          conv => lhs; rw [ha]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hb]
      rw [hmod_nat _ hlt_w, hmod_nat _ hlt_v] at h1
      have hpos_v' : 0 < (if (shiftPos s.stone false).val + c < n then (shiftPos s.stone false).val + c
                          else (shiftPos s.stone false).val + c - n) := by
        rw [← hmod_nat _ hlt_v, ← hd, ← hinv_v, ← hr_v]; exact hpos_rv
      by_cases h0 : (shiftPos s.stone false).val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [h0] at h1 hpos_v'
        split at h1 <;> split at h1 <;> split at hpos_v' <;> omega
      · have ha : (shiftPos s.stone false).val + n - 1 = n + ((shiftPos s.stone false).val - 1) := by omega
        have hb : (shiftPos s.stone false).val - 1 < n := by omega
        rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
        split at h1 <;> split at h1 <;> split at hpos_v' <;> omega
    · have hp2_t : p2 = shiftPos p1 true := by simp [p2, hd]
      have h1 : rank s' p2 = (rank s' p1 + 1) % (n + 2) := by
        rw [hp2_t]; exact cyclicDist_shiftPos_right_true _ _
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      rw [hr_v, hr_w, hinv_v, hd] at h1
      change (s.inv w).val = ((shiftPos s.stone true).val + 1) % n
      have hlt_w := (s.inv w).isLt
      have hlt_v := (shiftPos s.stone true).isLt
      have hmod_nat : ∀ x < n, (x + c) % n = if x + c < n then x + c else x + c - n := by
        intro x hx
        by_cases hlt : x + c < n
        · simp [hlt, Nat.mod_eq_of_lt hlt]
        · simp only [hlt, ↓reduceIte]
          have ha : x + c = n + (x + c - n) := by omega
          have hb : x + c - n < n := by omega
          conv => lhs; rw [ha]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hb]
      rw [hmod_nat _ hlt_w, hmod_nat _ hlt_v] at h1
      by_cases htop : (shiftPos s.stone true).val + 1 < n
      · rw [Nat.mod_eq_of_lt htop]
        split at h1 <;> split at h1 <;> omega
      · have heq : (shiftPos s.stone true).val + 1 = n := by omega
        rw [heq, Nat.mod_self]
        split at h1 <;> split at h1 <;> omega
  have hjp1 : p1 ≠ j := shiftPos_ne_self (by omega) j d
  have hp1p2 : p2 ≠ p1 := shiftPos_ne_self (by omega) p1 d
  have hjp2 : p2 ≠ j := shiftPos_twice_ne_self (by omega) j d
  have hjs_ne : shiftPos s.stone d ≠ s.stone := shiftPos_ne_self (by omega) s.stone d
  have hjs2_ne : shiftPos (shiftPos s.stone d) d ≠ s.stone := shiftPos_twice_ne_self hn s.stone d
  have hjs12_ne : shiftPos (shiftPos s.stone d) d ≠ shiftPos s.stone d :=
    shiftPos_ne_self (by omega) (shiftPos s.stone d) d
  -- Step 1: window `(u, v)`
  have hs1 := step_local hn G s s' h.dir_eq h.stone_eq h.next_eq h.order
  rcases hs1 with ⟨hx1_1, hx2_1, hdir_1, hpos1_st, hst1_eq, hrep1_x1, hrep1_z, hst1_d, hrank1_z, hrank1_st, hord1⟩
  have hpair1 : (refractStep G2 s').inv (x2 n) = shiftPos ((refractStep G2 s').inv (x1 n)) true := by
    rw [hx1_1, hx2_1]; exact h.pair_adj
  have hst1_s' : (refractStep G2 s').stone = p1 := by
    rw [hst1_eq]; dsimp only [p1, j]; rw [hd']; exact if_neg (by rw [h.prerefr]; decide)
  have hdir1_s : (refractStep G s).dir = d := refractStep_dir_of_false G s huv_adj
  have hdir1_s' : (refractStep G2 s').dir = d := by rw [hdir_1, hdir1_s]
  have hst1_s : (refractStep G s).stone = shiftPos s.stone d := refractStep_stone_of_false G s huv_adj
  have ha1 : (refractStep G s).pos (refractStep G s).stone = u := by
    rw [refractStep_pos, hst1_s]; unfold State.swapAt; simp [d, hjs_ne, u]
  have hb1 : (refractStep G s).pos (shiftPos (refractStep G s).stone (refractStep G s).dir) = w := by
    rw [refractStep_pos, hst1_s, hdir1_s]; unfold State.swapAt; simp [d, hjs2_ne, hjs12_ne, hw_eq]
  have hpos1_p1 : (refractStep G2 s').pos p1 = embed u := by
    rw [← hst1_s', hpos1_st, ha1]
  have hpos1_p2 : (refractStep G2 s').pos p2 = embed w := by
    rw [refractStep_pos, hd']; simp [State.swapAt, hjp2, hp1p2, hw', p1, p2, j]
  have hpos1_j : (refractStep G2 s').pos j = embed v := by
    rw [refractStep_pos, hd']; simp [State.swapAt, hv', p1, j]
  have hnxt1_eq : (refractStep G2 s').pos (shiftPos (refractStep G2 s').stone (refractStep G2 s').dir) =
      embed ((refractStep G s).pos (shiftPos (refractStep G s).stone (refractStep G s).dir)) := by
    rw [hst1_s', hdir1_s', show shiftPos p1 d = p2 from rfl, hpos1_p2, hb1]
  -- Split on `G.adj u w`:
  by_cases huw : G.adj u w = false
  · -- Pre-pivotal (k = 1)
    have hpr1 : IsPrerefractive G (refractStep G s) := by
      unfold IsPrerefractive; rw [ha1, hb1]; exact huw
    refine ⟨1, 1, by omega, ⟨hpr1, hpair1, hdir_1, hpos1_st, hnxt1_eq, hord1⟩,
            fun h0 => by omega, ?_, ?_⟩
    · intro z
      simp only [netReplica, stepIter_succ, stepIter_zero, Int.add_zero]
      rw [hrep1_x1, hrep1_z z, hrank1_z z]
      have hmul : ((n : Int) + 2) * replicaDelta s z = (n : Int) * replicaDelta s z + 2 * replicaDelta s z := by
        rw [Int.add_mul]
      omega
    · simp only [netStone, netReplica, stepIter_succ, stepIter_zero, Int.add_zero]
      rw [hrep1_x1, hst1_d, hrank1_st]
      have hmul : ((n : Int) + 2) * stoneDelta G s = (n : Int) * stoneDelta G s + 2 * stoneDelta G s := by
        rw [Int.add_mul]
      omega
  · have huw_t : G.adj u w = true := by
      cases hc : G.adj u w
      · exact absurd hc huw
      · rfl
    have hadj1_G : G.adj ((refractStep G s).pos (refractStep G s).stone)
        ((refractStep G s).pos (shiftPos (refractStep G s).stone (refractStep G s).dir)) = true := by
      rw [ha1, hb1]; exact huw_t
    -- Step 2: refraction `(u, w)`
    have hs2 := step_local hn G (refractStep G s) (refractStep G2 s') hdir_1 hpos1_st hnxt1_eq hord1
    rcases hs2 with ⟨hx1_2, hx2_2, hdir_2, hpos2_st, hst2_eq, hrep2_x1, hrep2_z, hst2_d, hrank2_z, hrank2_st, hord2⟩
    have hpair2 : (refractStep G2 (refractStep G2 s')).inv (x2 n) =
        shiftPos ((refractStep G2 (refractStep G2 s')).inv (x1 n)) true := by
      rw [hx1_2, hx2_2]; exact hpair1
    have hst2_s' : (refractStep G2 (refractStep G2 s')).stone = p1 := by
      rw [hst2_eq, hadj1_G]; simp [hst1_s']
    have hdir2_s : (refractStep G (refractStep G s)).dir = !d := by
      rw [refractStep_dir_of_true G _ hadj1_G, hdir1_s]
    have hdir2_s' : (refractStep G2 (refractStep G2 s')).dir = !d := by rw [hdir_2, hdir2_s]
    have hst2_s : (refractStep G (refractStep G s)).stone = shiftPos s.stone d := by
      rw [refractStep_stone_of_true G _ hadj1_G, hst1_s]
    have hsh_p1_nd : shiftPos p1 (!d) = j := shiftPos_inv j d
    have hpos2_j : (refractStep G2 (refractStep G2 s')).pos j = embed v := by
      rw [refractStep_pos, hst1_s', hdir1_s', show shiftPos p1 d = p2 from rfl]
      simp [State.swapAt, Ne.symm hjp1, Ne.symm hjp2, hpos1_j]
    have ha2 : (refractStep G (refractStep G s)).pos (refractStep G (refractStep G s)).stone = w := by
      rw [refractStep_pos, hst2_s, ← hst1_s]; simp [State.swapAt, hb1]
    have hb2 : (refractStep G (refractStep G s)).pos
        (shiftPos (refractStep G (refractStep G s)).stone (refractStep G (refractStep G s)).dir) = v := by
      rw [refractStep_pos, hst2_s, hdir2_s, shiftPos_inv, hst1_s, hdir1_s]
      unfold State.swapAt
      simp only [d, Ne.symm hjs_ne, Ne.symm hjs2_ne, ↓reduceIte]
      rw [refractStep_pos]; simp [State.swapAt, d, v]
    have hnxt2_eq : (refractStep G2 (refractStep G2 s')).pos
        (shiftPos (refractStep G2 (refractStep G2 s')).stone (refractStep G2 (refractStep G2 s')).dir) =
        embed ((refractStep G (refractStep G s)).pos
          (shiftPos (refractStep G (refractStep G s)).stone (refractStep G (refractStep G s)).dir)) := by
      rw [hst2_s', hdir2_s', hsh_p1_nd, hpos2_j, hb2]
    by_cases hvw : G.adj v w = false
    · -- Post-pivotal (k = 2)
      have hpr2 : IsPrerefractive G (refractStep G (refractStep G s)) := by
        unfold IsPrerefractive; rw [ha2, hb2, G.symm]; exact hvw
      refine ⟨2, 2, by omega, ⟨hpr2, hpair2, hdir_2, hpos2_st, hnxt2_eq, hord2⟩,
              fun h0 => by omega, ?_, ?_⟩
      · intro z
        simp only [netReplica, stepIter_succ, stepIter_zero, Int.add_zero]
        rw [hrep1_x1, hrep2_x1, hrep1_z z, hrep2_z z]
        have hr := sub_add_sub (hrank1_z z) (hrank2_z z)
        rw [hr, Int.add_zero]; exact arith_local
      · simp only [netStone, netReplica, stepIter_succ, stepIter_zero, Int.add_zero]
        rw [hrep1_x1, hrep2_x1, hst1_d, hst2_d]
        have hr := sub_add_sub hrank1_st hrank2_st
        rw [hr, Int.add_zero]; exact arith_local
    · have hvw_t : G.adj v w = true := by
        cases hc : G.adj v w
        · exact absurd hc hvw
        · rfl
      have hwv_t : G.adj w v = true := by rw [G.symm]; exact hvw_t
      have hadj2_G : G.adj ((refractStep G (refractStep G s)).pos (refractStep G (refractStep G s)).stone)
          ((refractStep G (refractStep G s)).pos
            (shiftPos (refractStep G (refractStep G s)).stone (refractStep G (refractStep G s)).dir)) = true := by
        rw [ha2, hb2]; exact hwv_t
      -- Step 3: refraction `(w, v)`
      have hs3 := step_local hn G (refractStep G (refractStep G s))
        (refractStep G2 (refractStep G2 s')) hdir_2 hpos2_st hnxt2_eq hord2
      rcases hs3 with ⟨hx1_3, hx2_3, hdir_3, hpos3_st, hst3_eq, hrep3_x1, hrep3_z, hst3_d, hrank3_z, hrank3_st, hord3⟩
      have hpair3 : (refractStep G2 (refractStep G2 (refractStep G2 s'))).inv (x2 n) =
          shiftPos ((refractStep G2 (refractStep G2 (refractStep G2 s'))).inv (x1 n)) true := by
        rw [hx1_3, hx2_3]; exact hpair2
      have hst3_s' : (refractStep G2 (refractStep G2 (refractStep G2 s'))).stone = p1 := by
        rw [hst3_eq, hadj2_G]; simp [hst2_s']
      have hdir3_s : (refractStep G (refractStep G (refractStep G s))).dir = d := by
        rw [refractStep_dir_of_true G _ hadj2_G, hdir2_s]; simp
      have hdir3_s' : (refractStep G2 (refractStep G2 (refractStep G2 s'))).dir = d := by
        rw [hdir_3, hdir3_s]
      have hst3_s : (refractStep G (refractStep G (refractStep G s))).stone = shiftPos s.stone d := by
        rw [refractStep_stone_of_true G _ hadj2_G, hst2_s]
      have hpos2_p2 : (refractStep G2 (refractStep G2 s')).pos p2 = embed u := by
        rw [refractStep_pos, hst1_s', hdir1_s', show shiftPos p1 d = p2 from rfl]
        simp [State.swapAt, hp1p2, hpos1_p1]
      have hpos3_p2 : (refractStep G2 (refractStep G2 (refractStep G2 s'))).pos p2 = embed u := by
        rw [refractStep_pos, hst2_s', hdir2_s', hsh_p1_nd]
        simp [State.swapAt, hp1p2, hjp2, hpos2_p2]
      have ha3 : (refractStep G (refractStep G (refractStep G s))).pos
          (refractStep G (refractStep G (refractStep G s))).stone = v := by
        rw [refractStep_pos, hst3_s, ← hst2_s]; simp [State.swapAt, hb2]
      have hb3 : (refractStep G (refractStep G (refractStep G s))).pos
          (shiftPos (refractStep G (refractStep G (refractStep G s))).stone
            (refractStep G (refractStep G (refractStep G s))).dir) = u := by
        rw [refractStep_pos, hst3_s, hdir3_s, hst2_s, hdir2_s, shiftPos_inv]
        simp only [State.swapAt, hjs12_ne, hjs2_ne, ↓reduceIte]
        rw [refractStep_pos, hst1_s, hdir1_s]
        simp only [State.swapAt, hjs12_ne, ↓reduceIte]
        rw [← hst1_s]; exact ha1
      have hnxt3_eq : (refractStep G2 (refractStep G2 (refractStep G2 s'))).pos
          (shiftPos (refractStep G2 (refractStep G2 (refractStep G2 s'))).stone
            (refractStep G2 (refractStep G2 (refractStep G2 s'))).dir) =
          embed ((refractStep G (refractStep G (refractStep G s))).pos
            (shiftPos (refractStep G (refractStep G (refractStep G s))).stone
              (refractStep G (refractStep G (refractStep G s))).dir)) := by
        rw [hst3_s', hdir3_s', show shiftPos p1 d = p2 from rfl, hpos3_p2, hb3]
      have hpr3 : IsPrerefractive G (refractStep G (refractStep G (refractStep G s))) := by
        unfold IsPrerefractive; rw [ha3, hb3, G.symm]; exact huv_adj
      refine ⟨3, 3, by omega, ⟨hpr3, hpair3, hdir_3, hpos3_st, hnxt3_eq, hord3⟩,
              fun h0 => by omega, ?_, ?_⟩
      · intro z
        simp only [netReplica, stepIter_succ, stepIter_zero, Int.add_zero]
        rw [hrep1_x1, hrep2_x1, hrep3_x1, hrep1_z z, hrep2_z z, hrep3_z z]
        have hr := sub_add_sub3 (hrank1_z z) (hrank2_z z) (hrank3_z z)
        rw [hr, Int.add_zero, Int.add_zero]; exact arith_local
      · simp only [netStone, netReplica, stepIter_succ, stepIter_zero, Int.add_zero]
        rw [hrep1_x1, hrep2_x1, hrep3_x1, hst1_d, hst2_d, hst3_d]
        have hr := sub_add_sub3 hrank1_st hrank2_st hrank3_st
        rw [hr, Int.add_zero, Int.add_zero]; exact arith_local

/-- Case A of `macro_step`: when the next vertex `s'.pos p2` is in `{x1, x2}`, `joinK2 G`
executes a 6-step crossing of `(x1, x2)` while `G` stays at `s` (`k = 0`). -/
private theorem macro_step_cross {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (h : Rel G s s')
    (hp2_ge : ¬ (s'.pos (shiftPos (shiftPos s'.stone s.dir) s.dir)).val < n) :
    ∃ (k' k : Nat), 0 < k' ∧
      Rel G (stepIter G k s) (stepIter (SimpleGraph.joinK2 G) k' s') ∧
      (k = 0 → netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = -2 * dirSign s.dir) ∧
      (∀ z : Fin n,
        (n : Int) * netReplica (SimpleGraph.joinK2 G) s' k' (embed z) -
        ((n : Int) + 2) * netReplica G s k z +
        2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' s')
               ((stepIter (SimpleGraph.joinK2 G) k' s').inv (embed z)) : Int) -
             (rank s' (s'.inv (embed z)) : Int)) +
        2 * netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = 0) ∧
      ((n : Int) * netStone (SimpleGraph.joinK2 G) s' k' -
       ((n : Int) + 2) * netStone G s k +
       2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' s')
              (stepIter (SimpleGraph.joinK2 G) k' s').stone : Int) -
            (rank s' s'.stone : Int)) +
       2 * netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = 0) := by
  let G2 := SimpleGraph.joinK2 G
  let j := s'.stone
  let d := s.dir
  have hd' : s'.dir = d := h.dir_eq
  let p1 := shiftPos j d
  let p2 := shiftPos p1 d
  let p3 := shiftPos p2 d
  let u := s.pos s.stone
  let v := s.pos (shiftPos s.stone d)
  have hu' : s'.pos j = embed u := h.stone_eq
  have hv' : s'.pos p1 = embed v := by
    have h1 := h.next_eq; rw [hd'] at h1; exact h1
  have huv_adj : G.adj u v = false := h.prerefr
  have huv_adj2 : G2.adj (embed u) (embed v) = false := by
    rw [joinK2_adj_embed]; exact huv_adj
  let y1 : Fin (n + 2) := if d then x1 n else x2 n
  let y2 : Fin (n + 2) := if d then x2 n else x1 n
  have hy1_pos : s'.pos p2 = y1 := by
    have hp2_ge' : ¬ (s'.pos p2).val < n := hp2_ge
    have hp2_x : s'.pos p2 = x1 n ∨ s'.pos p2 = x2 n := by
      have hlt := (s'.pos p2).isLt
      by_cases h1 : (s'.pos p2).val = n
      · left; exact Fin.ext h1
      · right; exact Fin.ext (by change (s'.pos p2).val = n + 1; omega)
    cases hd : d
    · simp only [y1, hd, Bool.false_eq_true, ↓reduceIte]
      rcases hp2_x with h1 | h2
      · exfalso
        have hinv1 : s'.inv (x1 n) = p2 := by rw [← h1, s'.left_inv]
        have hinv2 : s'.inv (x2 n) = p1 := by
          rw [h.pair_adj, hinv1]
          have hp2_f : p2 = shiftPos p1 false := by simp [p2, hd]
          rw [hp2_f]; exact shiftPos_inv p1 false
        have hpos_p1 : s'.pos p1 = x2 n := by rw [← hinv2, s'.right_inv]
        rw [hv'] at hpos_p1
        exact embed_ne_x2 v hpos_p1
      · exact h2
    · simp only [y1, hd, ↓reduceIte]
      rcases hp2_x with h1 | h2
      · exact h1
      · exfalso
        have hinv2 : s'.inv (x2 n) = p2 := by rw [← h2, s'.left_inv]
        have hinv1 : s'.inv (x1 n) = p1 := by
          have hsh : shiftPos (s'.inv (x2 n)) false = shiftPos (shiftPos (s'.inv (x1 n)) true) false :=
            congrArg (fun p => shiftPos p false) h.pair_adj
          have hinv_t : shiftPos (shiftPos (s'.inv (x1 n)) true) false = s'.inv (x1 n) :=
            shiftPos_inv (s'.inv (x1 n)) true
          rw [hinv_t, hinv2] at hsh
          have hp2_t : p2 = shiftPos p1 true := by simp [p2, hd]
          have hinv_p1 : shiftPos (shiftPos p1 true) false = p1 := shiftPos_inv p1 true
          rw [hp2_t, hinv_p1] at hsh
          exact hsh.symm
        have hpos_p1 : s'.pos p1 = x1 n := by rw [← hinv1, s'.right_inv]
        rw [hv'] at hpos_p1
        exact embed_ne_x1 v hpos_p1
  have hy2_pos : s'.pos p3 = y2 := by
    have hinv1 : s'.inv y1 = p2 := by rw [← hy1_pos, s'.left_inv]
    have hinv2 : s'.inv y2 = p3 := by
      cases hd : d
      · simp only [y1, y2, hd, Bool.false_eq_true, ↓reduceIte] at hinv1 ⊢
        have hsh : shiftPos (s'.inv (x2 n)) false = shiftPos (shiftPos (s'.inv (x1 n)) true) false :=
          congrArg (fun p => shiftPos p false) h.pair_adj
        have hinv_t : shiftPos (shiftPos (s'.inv (x1 n)) true) false = s'.inv (x1 n) :=
          shiftPos_inv (s'.inv (x1 n)) true
        rw [hinv_t, hinv1] at hsh
        have hp3_f : p3 = shiftPos p2 false := by simp [p3, hd]
        rw [hp3_f]; exact hsh.symm
      · simp only [y1, y2, hd, ↓reduceIte] at hinv1 ⊢
        rw [h.pair_adj, hinv1]; simp [p3, hd]
    rw [← hinv2, s'.right_inv]
  have hjp1 : j ≠ p1 := (shiftPos_ne_self (by omega) j d).symm
  have hjp2 : j ≠ p2 := (shiftPos_twice_ne_self (by omega) j d).symm
  have hp1p2 : p1 ≠ p2 := (shiftPos_ne_self (by omega) p1 d).symm
  have hp1p3 : p1 ≠ p3 := (shiftPos_twice_ne_self (by omega) p1 d).symm
  have hp2p3 : p2 ≠ p3 := (shiftPos_ne_self (by omega) p2 d).symm
  have hjp3 : j ≠ p3 := by
    intro heq
    have hpos : s'.pos j = s'.pos p3 := congrArg s'.pos heq
    rw [hu', hy2_pos] at hpos
    cases hd : d <;> simp [y2, hd] at hpos
    · exact embed_ne_x1 u hpos
    · exact embed_ne_x2 u hpos
  have hy1_univ : G2.IsUniversal y1 := by
    cases hd : d <;> simp [y1, hd]
    · exact SimpleGraph.joinK2_isUniversal_right G
    · exact SimpleGraph.joinK2_isUniversal_left G
  have hy2_univ : G2.IsUniversal y2 := by
    cases hd : d <;> simp [y2, hd]
    · exact SimpleGraph.joinK2_isUniversal_left G
    · exact SimpleGraph.joinK2_isUniversal_right G
  have hy1_ne_u : embed u ≠ y1 := by cases hd : d <;> simp [y1, hd, embed_ne_x1, embed_ne_x2]
  have hy1_ne_v : embed v ≠ y1 := by cases hd : d <;> simp [y1, hd, embed_ne_x1, embed_ne_x2]
  have hy2_ne_u : embed u ≠ y2 := by cases hd : d <;> simp [y2, hd, embed_ne_x1, embed_ne_x2]
  have hy2_ne_v : embed v ≠ y2 := by cases hd : d <;> simp [y2, hd, embed_ne_x1, embed_ne_x2]
  have hy1_ne_y2 : y1 ≠ y2 := by cases hd : d <;> simp [y1, y2, hd, x1_ne_x2, (x1_ne_x2 n).symm]
  have hu_ne_v : embed u ≠ embed v := fun heq => hjp1 (s'.pos_inj (hu'.trans (heq.trans hv'.symm)))
  have hadj_uy1 : G2.adj (embed u) y1 = true := by rw [G2.symm]; exact hy1_univ _ hy1_ne_u
  have hadj_y1v : G2.adj y1 (embed v) = true := hy1_univ _ hy1_ne_v
  have hadj_vu : G2.adj (embed v) (embed u) = false := by rw [G2.symm]; exact huv_adj2
  have hadj_vy2 : G2.adj (embed v) y2 = true := by rw [G2.symm]; exact hy2_univ _ hy2_ne_v
  have hadj_y2u : G2.adj y2 (embed u) = true := hy2_univ _ hy2_ne_u
  -- Apply `flip_three_steps` TWICE (steps 0..2 across `y1`, steps 3..5 across `y2`)!
  have hf1 := flip_three_steps (by omega) G2 s'
    (by rw [hd', show shiftPos s'.stone d = p1 from rfl, hu', hv']; exact huv_adj2)
    (by rw [hd', show shiftPos s'.stone d = p1 from rfl, show shiftPos p1 d = p2 from rfl, hu', hy1_pos]; exact hadj_uy1)
    (by rw [hd', show shiftPos s'.stone d = p1 from rfl, show shiftPos p1 d = p2 from rfl, hv', hy1_pos]; exact by rw [G2.symm]; exact hadj_y1v)
  let t3 := stepIter G2 3 s'
  have ht3_st : t3.stone = p1 := by simpa [t3, j, d, p1, hd'] using hf1.1
  have ht3_dir : t3.dir = d := by simpa [t3, d, hd'] using hf1.2.1
  have ht3_j : t3.pos j = y1 := by simpa [t3, j, d, p1, p2, hd', hy1_pos] using hf1.2.2.1
  have ht3_p1 : t3.pos p1 = embed v := by simpa [t3, j, d, p1, hd', hv'] using hf1.2.2.2.1
  have ht3_p2 : t3.pos p2 = embed u := by simpa [t3, j, d, p1, p2, hd', hu'] using hf1.2.2.2.2.1
  have ht3_other : ∀ q, q ≠ j → q ≠ p1 → q ≠ p2 → t3.pos q = s'.pos q := by
    intro q h0 h1 h2
    have h1' : q ≠ shiftPos s'.stone s'.dir := by rw [hd']; exact h1
    have h2' : q ≠ shiftPos (shiftPos s'.stone s'.dir) s'.dir := by rw [hd']; exact h2
    exact hf1.2.2.2.2.2.1 q h0 h1' h2'
  have ht3_p3 : t3.pos p3 = y2 := by
    rw [ht3_other p3 (Ne.symm hjp3) (Ne.symm hp1p3) (Ne.symm hp2p3), hy2_pos]
  have hf2 := flip_three_steps (by omega) G2 t3
    (by rw [ht3_st, ht3_dir, show shiftPos p1 d = p2 from rfl, ht3_p1, ht3_p2]; exact hadj_vu)
    (by rw [ht3_st, ht3_dir, show shiftPos p1 d = p2 from rfl, show shiftPos p2 d = p3 from rfl, ht3_p1, ht3_p3]; exact hadj_vy2)
    (by rw [ht3_st, ht3_dir, show shiftPos p1 d = p2 from rfl, show shiftPos p2 d = p3 from rfl, ht3_p2, ht3_p3]; exact by rw [G2.symm]; exact hadj_y2u)
  let t6 := stepIter G2 3 t3
  have ht6_eq : stepIter G2 6 s' = t6 := by
    rw [show (6 : Nat) = 3 + 3 from rfl, stepIter_add]
  have ht6_st : t6.stone = p2 := by simpa [t6, ht3_st, ht3_dir, p2] using hf2.1
  have ht6_dir : t6.dir = d := by simpa [t6, ht3_dir] using hf2.2.1
  have ht6_p1 : t6.pos p1 = y2 := by simpa [t6, ht3_st, ht3_dir, p2, p3, ht3_p3] using hf2.2.2.1
  have ht6_p2 : t6.pos p2 = embed u := by simpa [t6, ht3_st, ht3_dir, p2, ht3_p2] using hf2.2.2.2.1
  have ht6_p3 : t6.pos p3 = embed v := by simpa [t6, ht3_st, ht3_dir, p2, p3, ht3_p1] using hf2.2.2.2.2.1
  have ht6_other3 : ∀ q, q ≠ p1 → q ≠ p2 → q ≠ p3 → t6.pos q = t3.pos q := by
    intro q h1 h2 h3
    have h1' : q ≠ t3.stone := by rw [ht3_st]; exact h1
    have h2' : q ≠ shiftPos t3.stone t3.dir := by rw [ht3_st, ht3_dir]; exact h2
    have h3' : q ≠ shiftPos (shiftPos t3.stone t3.dir) t3.dir := by rw [ht3_st, ht3_dir]; exact h3
    exact hf2.2.2.2.2.2.1 q h1' h2' h3'
  have ht6_j : t6.pos j = y1 := by rw [ht6_other3 j hjp1 hjp2 hjp3, ht3_j]
  have ht6_other : ∀ p, p ≠ j → p ≠ p1 → p ≠ p2 → p ≠ p3 → t6.pos p = s'.pos p := by
    intro p h0 h1 h2 h3; rw [ht6_other3 p h1 h2 h3, ht3_other p h0 h1 h2]
  have ht6_inv_y1 : t6.inv y1 = j := by rw [← ht6_j, t6.left_inv]
  have ht6_inv_y2 : t6.inv y2 = p1 := by rw [← ht6_p1, t6.left_inv]
  have ht6_inv_u : t6.inv (embed u) = p2 := by rw [← ht6_p2, t6.left_inv]
  have ht6_inv_v : t6.inv (embed v) = p3 := by rw [← ht6_p3, t6.left_inv]
  have ht6_inv_other : ∀ z : Fin n, z ≠ u → z ≠ v → t6.inv (embed z) = s'.inv (embed z) := by
    intro z hzu hzv
    have h0 : s'.inv (embed z) ≠ j := fun heq => hzu (embed_inj (by rw [← hu', ← heq, s'.right_inv]))
    have h1 : s'.inv (embed z) ≠ p1 := fun heq => hzv (embed_inj (by rw [← hv', ← heq, s'.right_inv]))
    have h2 : s'.inv (embed z) ≠ p2 := fun heq => by
      have := congrArg s'.pos heq; rw [s'.right_inv, hy1_pos] at this
      cases hd : d <;> simp [y1, hd] at this
      · exact embed_ne_x2 z this
      · exact embed_ne_x1 z this
    have h3 : s'.inv (embed z) ≠ p3 := fun heq => by
      have := congrArg s'.pos heq; rw [s'.right_inv, hy2_pos] at this
      cases hd : d <;> simp [y2, hd] at this
      · exact embed_ne_x1 z this
      · exact embed_ne_x2 z this
    have hpos_eq : t6.pos (s'.inv (embed z)) = embed z := by
      rw [ht6_other (s'.inv (embed z)) h0 h1 h2 h3, s'.right_inv]
    exact (congrArg t6.inv hpos_eq).symm.trans (t6.left_inv _)
  have hpair6 : t6.inv (x2 n) = shiftPos (t6.inv (x1 n)) true := by
    cases hd : d
    · simp only [y1, y2, hd, Bool.false_eq_true, ↓reduceIte] at ht6_inv_y1 ht6_inv_y2
      rw [ht6_inv_y1, ht6_inv_y2]
      have hp1_f : p1 = shiftPos j false := by simp [p1, hd]
      rw [hp1_f]; exact (shiftPos_inv j false).symm
    · simp only [y1, y2, hd, ↓reduceIte] at ht6_inv_y1 ht6_inv_y2
      rw [ht6_inv_y1, ht6_inv_y2]; simp [p1, hd]
  have hrank_shift : ∀ p : Fin (n + 2),
      rank t6 p = (rank s' p + if d then 2 else n) % (n + 2) := by
    intro p
    unfold rank
    have hsx2 : s'.inv (x2 n) = if d then p3 else p2 := by
      cases hd : d
      · simp only [y1, hd, Bool.false_eq_true, ↓reduceIte] at hy1_pos ⊢
        rw [← hy1_pos, s'.left_inv]
      · simp only [y2, hd, ↓reduceIte] at hy2_pos ⊢
        rw [← hy2_pos, s'.left_inv]
    have htx2 : t6.inv (x2 n) = if d then p1 else j := by
      cases hd : d
      · simp only [y1, hd, Bool.false_eq_true, ↓reduceIte] at ht6_inv_y1 ⊢
        exact ht6_inv_y1
      · simp only [y2, hd, ↓reduceIte] at ht6_inv_y2 ⊢
        exact ht6_inv_y2
    rw [hsx2, htx2]
    cases hd : d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp2_def : p2 = shiftPos (shiftPos j false) false := by simp [p2, p1, hd]
      have hsh_p2 : shiftPos (shiftPos (shiftPos j false) false) true = shiftPos j false :=
        shiftPos_inv (shiftPos j false) false
      have hsh_j : shiftPos (shiftPos j false) true = j := shiftPos_inv j false
      rw [hp2_def, hsh_p2]
      have h2 : shiftPos j true = shiftPos (shiftPos (shiftPos j false) true) true := by rw [hsh_j]
      rw [h2, cyclicDist_shiftPos_left_true, cyclicDist_shiftPos_left_true]
      have hlt := cyclicDist_lt (shiftPos j false) p
      by_cases h0 : cyclicDist (shiftPos j false) p = 0
      · rw [h0]; simp only [Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : n + 2 - 1 < n + 2)]
        have ha : n + 2 - 1 + (n + 2) - 1 = (n + 2) + n := by omega
        rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · by_cases h1' : cyclicDist (shiftPos j false) p = 1
        · rw [h1']
          have ha : 1 + (n + 2) - 1 = n + 2 := by omega
          rw [ha, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n + 2 - 1 < n + 2)]
          have hb : 1 + n = n + 1 := by omega
          rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
        · have ha : cyclicDist (shiftPos j false) p + (n + 2) - 1 =
              (n + 2) + (cyclicDist (shiftPos j false) p - 1) := by omega
          have hlta : cyclicDist (shiftPos j false) p - 1 < n + 2 := by omega
          rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt hlta]
          have hb : cyclicDist (shiftPos j false) p - 1 + (n + 2) - 1 =
              (n + 2) + (cyclicDist (shiftPos j false) p - 2) := by omega
          have hltb : cyclicDist (shiftPos j false) p - 2 < n + 2 := by omega
          rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt hltb]
          have hc : cyclicDist (shiftPos j false) p + n =
              (n + 2) + (cyclicDist (shiftPos j false) p - 2) := by omega
          rw [hc, Nat.add_mod_left, Nat.mod_eq_of_lt hltb]
    · simp only [↓reduceIte]
      have hp3_def : p3 = shiftPos (shiftPos p1 true) true := by simp [p3, p2, hd]
      rw [hp3_def]
      conv => rhs; arg 1; arg 1; rw [cyclicDist_shiftPos_left_true, cyclicDist_shiftPos_left_true]
      have hlt := cyclicDist_lt (shiftPos p1 true) p
      by_cases h0 : cyclicDist (shiftPos p1 true) p = 0
      · rw [h0]; simp only [Nat.zero_add]
        have hlt1 : n + 2 - 1 < n + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt1]
        have ha : n + 2 - 1 + (n + 2) - 1 = (n + 2) + n := by omega
        rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n < n + 2), Nat.mod_self]
      · by_cases h1' : cyclicDist (shiftPos p1 true) p = 1
        · rw [h1']
          have ha : 1 + (n + 2) - 1 = n + 2 := by omega
          have hlt1 : n + 2 - 1 < n + 2 := by omega
          rw [ha, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hlt1]
          have hb : n + 2 - 1 + 2 = (n + 2) + 1 := by omega
          rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
        · have ha : cyclicDist (shiftPos p1 true) p + (n + 2) - 1 =
              (n + 2) + (cyclicDist (shiftPos p1 true) p - 1) := by omega
          have hlta : cyclicDist (shiftPos p1 true) p - 1 < n + 2 := by omega
          rw [ha, Nat.add_mod_left, Nat.mod_eq_of_lt hlta]
          have hb : cyclicDist (shiftPos p1 true) p - 1 + (n + 2) - 1 =
              (n + 2) + (cyclicDist (shiftPos p1 true) p - 2) := by omega
          have hltb : cyclicDist (shiftPos p1 true) p - 2 < n + 2 := by omega
          rw [hb, Nat.add_mod_left, Nat.mod_eq_of_lt hltb]
          have hc : cyclicDist (shiftPos p1 true) p - 2 + 2 = cyclicDist (shiftPos p1 true) p := by omega
          rw [hc, Nat.mod_eq_of_lt hlt]
  have hnet_rep : ∀ w : Fin (n + 2), netReplica G2 s' 6 w =
      if w = embed u then 2 * dirSign d
      else if w = embed v then 2 * dirSign d
      else if w = y1 then -2 * dirSign d
      else if w = y2 then -2 * dirSign d
      else 0 := by
    intro w
    rw [show (6 : Nat) = 3 + 3 from rfl, netReplica_add]
    have hr1 : netReplica G2 s' 3 w =
        if w = embed u then 2 * dirSign d else if w = y1 then -2 * dirSign d else 0 := by
      simpa [j, d, p1, p2, hd', hu', hy1_pos] using hf1.2.2.2.2.2.2.1 w
    have hr2 : netReplica G2 t3 3 w =
        if w = embed v then 2 * dirSign d else if w = y2 then -2 * dirSign d else 0 := by
      simpa [t3, ht3_st, ht3_dir, p2, p3, ht3_p1, ht3_p3] using hf2.2.2.2.2.2.2.1 w
    rw [hr1, hr2]
    by_cases hwu : w = embed u
    · subst hwu; simp [hu_ne_v, hy2_ne_u]
    · by_cases hwv : w = embed v
      · subst hwv; simp [hwu, hy1_ne_v]
      · by_cases hwy1 : w = y1
        · subst hwy1; simp [hwu, hwv, hy1_ne_y2]
        · by_cases hwy2 : w = y2
          · subst hwy2; simp [hwu, hwv, hwy1]
          · simp [hwu, hwv, hwy1, hwy2]
  have hnet_x1 : netReplica G2 s' 6 (x1 n) = -2 * dirSign d := by
    rw [hnet_rep (x1 n)]
    cases hd : d
    · simp [y1, y2, hd, (embed_ne_x1 u).symm, (embed_ne_x1 v).symm, x1_ne_x2]
    · simp [y1, hd, (embed_ne_x1 u).symm, (embed_ne_x1 v).symm]
  have hnet_st : netStone G2 s' 6 = 2 * dirSign d := by
    rw [show (6 : Nat) = 3 + 3 from rfl, netStone_add]
    have hs1 : netStone G2 s' 3 = dirSign d := by simpa [hd'] using hf1.2.2.2.2.2.2.2
    have hs2 : netStone G2 t3 3 = dirSign d := by simpa [t3, ht3_dir] using hf2.2.2.2.2.2.2.2
    rw [hs1, hs2]; omega
  have hr_s_j : rank s' j = if d then n - 2 else 1 := by
    have hsx2 : s'.inv (x2 n) = if d then p3 else p2 := by
      cases hd : d
      · simp only [y1, hd, Bool.false_eq_true, ↓reduceIte] at hy1_pos ⊢
        rw [← hy1_pos, s'.left_inv]
      · simp only [y2, hd, ↓reduceIte] at hy2_pos ⊢
        rw [← hy2_pos, s'.left_inv]
    unfold rank; rw [hsx2]
    cases hd : d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp2_def : p2 = shiftPos (shiftPos j false) false := by simp [p2, p1, hd]
      have hsh_p2 : shiftPos (shiftPos (shiftPos j false) false) true = shiftPos j false :=
        shiftPos_inv (shiftPos j false) false
      rw [hp2_def, hsh_p2, cyclicDist_shiftPos_left_false, (cyclicDist_eq_zero_iff _ _).mpr rfl]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
    · simp only [↓reduceIte]
      have hp3_def : p3 = shiftPos (shiftPos (shiftPos j true) true) true := by simp [p3, p2, p1, hd]
      rw [hp3_def, cyclicDist_shiftPos_left_true, cyclicDist_shiftPos_left_true,
          cyclicDist_shiftPos_left_true, cyclicDist_shiftPos_left_true,
          (cyclicDist_eq_zero_iff _ _).mpr rfl]
      have h1 : (0 + (n + 2) - 1) % (n + 2) = n + 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      rw [h1]
      have h2 : (n + 1 + (n + 2) - 1) % (n + 2) = n := by
        have : n + 1 + (n + 2) - 1 = (n + 2) + n := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h2]
      have h3 : (n + (n + 2) - 1) % (n + 2) = n - 1 := by
        have : n + (n + 2) - 1 = (n + 2) + (n - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h3]
      have h4 : (n - 1 + (n + 2) - 1) % (n + 2) = n - 2 := by
        have : n - 1 + (n + 2) - 1 = (n + 2) + (n - 2) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      exact h4
  have hr_s_p1 : rank s' p1 = if d then n - 1 else 0 := by
    cases hd : d
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : rank s' p1 = (rank s' j + (n + 2) - 1) % (n + 2) := by
        simp only [p1, hd]; exact cyclicDist_shiftPos_right_false _ _
      rw [h1, hr_s_j]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have : 1 + (n + 2) - 1 = n + 2 := by omega
      rw [this, Nat.mod_self]
    · simp only [↓reduceIte]
      have h1 : rank s' p1 = (rank s' j + 1) % (n + 2) := by
        simp only [p1, hd]; exact cyclicDist_shiftPos_right_true _ _
      rw [h1, hr_s_j]; simp only [hd, ↓reduceIte]
      have : n - 2 + 1 = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hr_t6_p2 : rank t6 p2 = if d then 0 else n - 1 := by
    rw [hrank_shift p2]
    have hr_s_p2 : rank s' p2 = if d then n else n + 1 := by
      cases hd : d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : p2 = s'.inv (x2 n) := by
          simp only [y1, hd, Bool.false_eq_true, ↓reduceIte] at hy1_pos
          rw [← hy1_pos, s'.left_inv]
        rw [this]; exact rank_x2 h
      · simp only [↓reduceIte]
        have : p2 = s'.inv (x1 n) := by
          simp only [y1, hd, ↓reduceIte] at hy1_pos
          rw [← hy1_pos, s'.left_inv]
        rw [this]; exact rank_x1 h
    rw [hr_s_p2]
    cases hd : d <;> simp
    · have : n + 1 + n = (n + 2) + (n - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hr_t6_p3 : rank t6 p3 = if d then 1 else n - 2 := by
    rw [hrank_shift p3]
    have hr_s_p3 : rank s' p3 = if d then n + 1 else n := by
      cases hd : d
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : p3 = s'.inv (x1 n) := by
          simp only [y2, hd, Bool.false_eq_true, ↓reduceIte] at hy2_pos
          rw [← hy2_pos, s'.left_inv]
        rw [this]; exact rank_x1 h
      · simp only [↓reduceIte]
        have : p3 = s'.inv (x2 n) := by
          simp only [y2, hd, ↓reduceIte] at hy2_pos
          rw [← hy2_pos, s'.left_inv]
        rw [this]; exact rank_x2 h
    rw [hr_s_p3]
    cases hd : d <;> simp
    · have : n + n = (n + 2) + (n - 2) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have : n + 1 + 2 = (n + 2) + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hrank_inj : ∀ a b : Fin (n + 2), rank s' a = rank s' b → a = b := by
    intro a b heq
    unfold rank cyclicDist at heq
    let base := (shiftPos (s'.inv (x2 n)) true).val
    have hlt_a := a.isLt; have hlt_b := b.isLt
    have hbase : base < n + 2 := (shiftPos _ true).isLt
    apply Fin.ext
    by_cases ha : base ≤ a.val <;> by_cases hb : base ≤ b.val
    · have h1 : a.val + (n + 2) - base = (n + 2) + (a.val - base) := by omega
      have h2 : b.val + (n + 2) - base = (n + 2) + (b.val - base) := by omega
      have hlta : a.val - base < n + 2 := by omega
      have hltb : b.val - base < n + 2 := by omega
      change (a.val + (n + 2) - base) % (n + 2) = (b.val + (n + 2) - base) % (n + 2) at heq
      rw [h1, h2, Nat.add_mod_left, Nat.add_mod_left,
          Nat.mod_eq_of_lt hlta, Nat.mod_eq_of_lt hltb] at heq; omega
    · have h1 : a.val + (n + 2) - base = (n + 2) + (a.val - base) := by omega
      have hlta : a.val - base < n + 2 := by omega
      have hltb : b.val + (n + 2) - base < n + 2 := by omega
      change (a.val + (n + 2) - base) % (n + 2) = (b.val + (n + 2) - base) % (n + 2) at heq
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlta, Nat.mod_eq_of_lt hltb] at heq; omega
    · have h2 : b.val + (n + 2) - base = (n + 2) + (b.val - base) := by omega
      have hlta : a.val + (n + 2) - base < n + 2 := by omega
      have hltb : b.val - base < n + 2 := by omega
      change (a.val + (n + 2) - base) % (n + 2) = (b.val + (n + 2) - base) % (n + 2) at heq
      rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hlta, Nat.mod_eq_of_lt hltb] at heq; omega
    · have hlta : a.val + (n + 2) - base < n + 2 := by omega
      have hltb : b.val + (n + 2) - base < n + 2 := by omega
      change (a.val + (n + 2) - base) % (n + 2) = (b.val + (n + 2) - base) % (n + 2) at heq
      rw [Nat.mod_eq_of_lt hlta, Nat.mod_eq_of_lt hltb] at heq; omega
  have hord6 : ∃ c : Nat, c < n ∧ ∀ z : Fin n, rank t6 (t6.inv (embed z)) = ((s.inv z).val + c) % n := by
    rcases h.order with ⟨c, hc_lt, hc⟩
    refine ⟨(c + if d then 2 else n - 2) % n, Nat.mod_lt _ (by omega), fun z => ?_⟩
    by_cases hzu : z = u
    · subst hzu
      rw [ht6_inv_u, hr_t6_p2]
      have hru : rank s' j = ((s.inv u).val + c) % n := by
        have : j = s'.inv (embed u) := by rw [← hu', s'.left_inv]
        rw [this]; exact hc u
      rw [hr_s_j] at hru
      cases hd : d <;> simp only [hd, ↓reduceIte, Bool.false_eq_true] at hru ⊢
      · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : ((s.inv u).val + (c + (n - 2))) % n = (((s.inv u).val + c) % n + (n - 2)) % n := by
          rw [← Nat.add_assoc, Nat.mod_add_mod]
        rw [h1, ← hru]
        have h2 : 1 + (n - 2) = n - 1 := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : ((s.inv u).val + (c + 2)) % n = (((s.inv u).val + c) % n + 2) % n := by
          rw [← Nat.add_assoc, Nat.mod_add_mod]
        rw [h1, ← hru]
        have h2 : n - 2 + 2 = n := by omega
        rw [h2, Nat.mod_self]
    · by_cases hzv : z = v
      · subst hzv
        rw [ht6_inv_v, hr_t6_p3]
        have hrv : rank s' p1 = ((s.inv v).val + c) % n := by
          have : p1 = s'.inv (embed v) := by rw [← hv', s'.left_inv]
          rw [this]; exact hc v
        rw [hr_s_p1] at hrv
        cases hd : d <;> simp only [hd, ↓reduceIte, Bool.false_eq_true] at hrv ⊢
        · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1 : ((s.inv v).val + (c + (n - 2))) % n = (((s.inv v).val + c) % n + (n - 2)) % n := by
            rw [← Nat.add_assoc, Nat.mod_add_mod]
          rw [h1, ← hrv, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1 : ((s.inv v).val + (c + 2)) % n = (((s.inv v).val + c) % n + 2) % n := by
            rw [← Nat.add_assoc, Nat.mod_add_mod]
          rw [h1, ← hrv]
          have h2 : n - 1 + 2 = n + 1 := by omega
          rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [ht6_inv_other z hzu hzv, hrank_shift]
        have hrz_lt : rank s' (s'.inv (embed z)) < n := rank_embed_lt h z
        have hrz_ne_j : rank s' (s'.inv (embed z)) ≠ rank s' j := fun heq =>
          hzu (embed_inj (by rw [← hu', ← hrank_inj _ _ heq, s'.right_inv]))
        have hrz_ne_p1 : rank s' (s'.inv (embed z)) ≠ rank s' p1 := fun heq =>
          hzv (embed_inj (by rw [← hv', ← hrank_inj _ _ heq, s'.right_inv]))
        rw [hr_s_j] at hrz_ne_j
        rw [hr_s_p1] at hrz_ne_p1
        have hrz := hc z
        cases hd : d <;> simp only [hd, ↓reduceIte, Bool.false_eq_true] at hrz_ne_j hrz_ne_p1 ⊢
        · have h1 : rank s' (s'.inv (embed z)) + n = (n + 2) + (rank s' (s'.inv (embed z)) - 2) := by omega
          have hlt2 : rank s' (s'.inv (embed z)) - 2 < n + 2 := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : ((s.inv z).val + (c + (n - 2))) % n = (((s.inv z).val + c) % n + (n - 2)) % n := by
            rw [← Nat.add_assoc, Nat.mod_add_mod]
          rw [h2, ← hrz]
          have h3 : rank s' (s'.inv (embed z)) + (n - 2) = n + (rank s' (s'.inv (embed z)) - 2) := by omega
          rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hlt2 : rank s' (s'.inv (embed z)) + 2 < n := by omega
          rw [Nat.mod_eq_of_lt (by omega)]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : ((s.inv z).val + (c + 2)) % n = (((s.inv z).val + c) % n + 2) % n := by
            rw [← Nat.add_assoc, Nat.mod_add_mod]
          rw [h2, ← hrz, Nat.mod_eq_of_lt hlt2]
  have hrel6 : Rel G s t6 :=
    ⟨h.prerefr, hpair6, ht6_dir, by rw [ht6_st, ht6_p2],
     by rw [ht6_st, ht6_dir, show shiftPos p2 d = p3 from rfl, ht6_p3], hord6⟩
  refine ⟨6, 0, by omega, hrel6, fun _ => hnet_x1, ?_, ?_⟩
  · intro z
    rw [ht6_eq, netReplica_zero, Int.mul_zero, Int.sub_zero, hnet_x1, hnet_rep (embed z)]
    by_cases hzu : z = u
    · subst hzu
      have h1 : s'.inv (embed u) = j := by rw [← hu', s'.left_inv]
      rw [ht6_inv_u, h1, hr_t6_p2, hr_s_j]
      simp only [↓reduceIte]
      cases hd : d <;> simp [dirSign] <;> omega
    · have hzu' : embed z ≠ embed u := fun he => hzu (embed_inj he)
      by_cases hzv : z = v
      · subst hzv
        have h1 : s'.inv (embed v) = p1 := by rw [← hv', s'.left_inv]
        rw [ht6_inv_v, h1, hr_t6_p3, hr_s_p1]
        simp only [hzu', ↓reduceIte]
        cases hd : d <;> simp [dirSign] <;> omega
      · have hzv' : embed z ≠ embed v := fun he => hzv (embed_inj he)
        have hzy1 : embed z ≠ y1 := by cases hd : d <;> simp [y1, hd, embed_ne_x1, embed_ne_x2]
        have hzy2 : embed z ≠ y2 := by cases hd : d <;> simp [y2, hd, embed_ne_x1, embed_ne_x2]
        simp only [hzu', hzv', hzy1, hzy2, ↓reduceIte, Int.mul_zero, Int.zero_add]
        rw [ht6_inv_other z hzu hzv, hrank_shift]
        have hrz_lt : rank s' (s'.inv (embed z)) < n := rank_embed_lt h z
        have hrz_ne_j : rank s' (s'.inv (embed z)) ≠ rank s' j := fun heq =>
          hzu (embed_inj (by rw [← hu', ← hrank_inj _ _ heq, s'.right_inv]))
        have hrz_ne_p1 : rank s' (s'.inv (embed z)) ≠ rank s' p1 := fun heq =>
          hzv (embed_inj (by rw [← hv', ← hrank_inj _ _ heq, s'.right_inv]))
        rw [hr_s_j] at hrz_ne_j
        rw [hr_s_p1] at hrz_ne_p1
        cases hd : d <;> simp only [hd, ↓reduceIte, Bool.false_eq_true, dirSign] at hrz_ne_j hrz_ne_p1 ⊢
        · have h1 : rank s' (s'.inv (embed z)) + n = (n + 2) + (rank s' (s'.inv (embed z)) - 2) := by omega
          have hlt2 : rank s' (s'.inv (embed z)) - 2 < n + 2 := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [ht6_eq, netStone_zero, Int.mul_zero, Int.sub_zero, hnet_st, hnet_x1, ht6_st, hr_t6_p2, hr_s_j]
    cases hd : d <;> simp [dirSign] <;> omega

/-- Combined macro-step simulation lemma for `Rel G s s'`. -/
theorem macro_step {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (h : Rel G s s') :
    ∃ (k' k : Nat), 0 < k' ∧
      Rel G (stepIter G k s) (stepIter (SimpleGraph.joinK2 G) k' s') ∧
      (k = 0 → netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = -2 * dirSign s.dir) ∧
      (∀ z : Fin n,
        (n : Int) * netReplica (SimpleGraph.joinK2 G) s' k' (embed z) -
        ((n : Int) + 2) * netReplica G s k z +
        2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' s')
               ((stepIter (SimpleGraph.joinK2 G) k' s').inv (embed z)) : Int) -
             (rank s' (s'.inv (embed z)) : Int)) +
        2 * netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = 0) ∧
      ((n : Int) * netStone (SimpleGraph.joinK2 G) s' k' -
       ((n : Int) + 2) * netStone G s k +
       2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' s')
              (stepIter (SimpleGraph.joinK2 G) k' s').stone : Int) -
            (rank s' s'.stone : Int)) +
       2 * netReplica (SimpleGraph.joinK2 G) s' k' (x1 n) = 0) := by
  by_cases hp2_lt : (s'.pos (shiftPos (shiftPos s'.stone s.dir) s.dir)).val < n
  · exact macro_step_local hn G h hp2_lt
  · exact macro_step_cross hn G h hp2_lt

/-- Accumulated macro-step trace state for Theorem 2. -/
structure TraceState {n : Nat} (G : SimpleGraph n) (s : State n) (s' : State (n + 2)) where
  tg : Nat
  tg2 : Nat
  rel : Rel G (stepIter G tg s) (stepIter (SimpleGraph.joinK2 G) tg2 s')
  id_z : ∀ z : Fin n,
    (n : Int) * netReplica (SimpleGraph.joinK2 G) s' tg2 (embed z) -
    ((n : Int) + 2) * netReplica G s tg z +
    2 * ((rank (stepIter (SimpleGraph.joinK2 G) tg2 s')
           ((stepIter (SimpleGraph.joinK2 G) tg2 s').inv (embed z)) : Int) -
         (rank s' (s'.inv (embed z)) : Int)) +
    2 * netReplica (SimpleGraph.joinK2 G) s' tg2 (x1 n) = 0
  id_st : (n : Int) * netStone (SimpleGraph.joinK2 G) s' tg2 -
    ((n : Int) + 2) * netStone G s tg +
    2 * ((rank (stepIter (SimpleGraph.joinK2 G) tg2 s')
           (stepIter (SimpleGraph.joinK2 G) tg2 s').stone : Int) -
         (rank s' s'.stone : Int)) +
    2 * netReplica (SimpleGraph.joinK2 G) s' tg2 (x1 n) = 0

/-- Advance a `TraceState` by one macro-step. -/
noncomputable def advanceTrace {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (tr : TraceState G s s') : TraceState G s s' :=
  let h := macro_step hn G tr.rel
  let k' := Classical.choose h
  let h1 := Classical.choose_spec h
  let k := Classical.choose h1
  let h2 := Classical.choose_spec h1
  { tg := tr.tg + k
    tg2 := tr.tg2 + k'
    rel := by
      rw [stepIter_add, stepIter_add]
      exact h2.2.1
    id_z := fun z => by
      rw [stepIter_add, netReplica_add, netReplica_add, netReplica_add]
      have ha := tr.id_z z
      have hb : (n : Int) * netReplica (SimpleGraph.joinK2 G) (stepIter (SimpleGraph.joinK2 G) tr.tg2 s') k' (embed z) -
        ((n : Int) + 2) * netReplica G (stepIter G tr.tg s) k z +
        2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' (stepIter (SimpleGraph.joinK2 G) tr.tg2 s'))
               ((stepIter (SimpleGraph.joinK2 G) k' (stepIter (SimpleGraph.joinK2 G) tr.tg2 s')).inv (embed z)) : Int) -
             (rank (stepIter (SimpleGraph.joinK2 G) tr.tg2 s')
               ((stepIter (SimpleGraph.joinK2 G) tr.tg2 s').inv (embed z)) : Int)) +
        2 * netReplica (SimpleGraph.joinK2 G) (stepIter (SimpleGraph.joinK2 G) tr.tg2 s') k' (x1 n) = 0 :=
        h2.2.2.2.1 z
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      omega
    id_st := by
      rw [stepIter_add, netStone_add, netStone_add, netReplica_add]
      have ha := tr.id_st
      have hb : (n : Int) * netStone (SimpleGraph.joinK2 G) (stepIter (SimpleGraph.joinK2 G) tr.tg2 s') k' -
        ((n : Int) + 2) * netStone G (stepIter G tr.tg s) k +
        2 * ((rank (stepIter (SimpleGraph.joinK2 G) k' (stepIter (SimpleGraph.joinK2 G) tr.tg2 s'))
               (stepIter (SimpleGraph.joinK2 G) k' (stepIter (SimpleGraph.joinK2 G) tr.tg2 s')).stone : Int) -
             (rank (stepIter (SimpleGraph.joinK2 G) tr.tg2 s')
               (stepIter (SimpleGraph.joinK2 G) tr.tg2 s').stone : Int)) +
        2 * netReplica (SimpleGraph.joinK2 G) (stepIter (SimpleGraph.joinK2 G) tr.tg2 s') k' (x1 n) = 0 :=
        h2.2.2.2.2
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      omega }

/-- Build the `m`-th macro-step `TraceState`. -/
noncomputable def buildTrace {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (hrel0 : Rel G s s') : Nat → TraceState G s s'
  | 0 => ⟨0, 0, hrel0, fun z => by simp, by simp⟩
  | m + 1 => advanceTrace hn G (buildTrace hn G hrel0 m)

theorem advanceTrace_tg2_lt {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (tr : TraceState G s s') :
    tr.tg2 < (advanceTrace hn G tr).tg2 := by
  unfold advanceTrace
  dsimp only
  have hpos := (Classical.choose_spec (Classical.choose_spec (macro_step hn G tr.rel))).1
  omega

theorem advanceTrace_tg_le {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (tr : TraceState G s s') :
    tr.tg ≤ (advanceTrace hn G tr).tg := by
  unfold advanceTrace; dsimp only; omega

theorem advanceTrace_k0 {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    {s : State n} {s' : State (n + 2)} (tr : TraceState G s s')
    (heq : tr.tg = (advanceTrace hn G tr).tg) :
    netReplica (SimpleGraph.joinK2 G) (stepIter (SimpleGraph.joinK2 G) tr.tg2 s')
      ((advanceTrace hn G tr).tg2 - tr.tg2) (x1 n) =
      -2 * dirSign (stepIter G tr.tg s).dir := by
  unfold advanceTrace at heq ⊢
  dsimp only at heq ⊢
  have hk0 : Classical.choose (Classical.choose_spec (macro_step hn G tr.rel)) = 0 := by omega
  have hsub : tr.tg2 + Classical.choose (macro_step hn G tr.rel) - tr.tg2 =
      Classical.choose (macro_step hn G tr.rel) := by omega
  rw [hsub]
  exact (Classical.choose_spec (Classical.choose_spec (macro_step hn G tr.rel))).2.2.1 hk0

end PairLift

/-- **Theorem 2 (Universal-Pair Insertion / Parity Monotonicity)**:
For any simple graph `G` on `n ≥ 3` vertices, if `G ∨ K₂` is ensnaring, then `G` is ensnaring
and non-revolutionary. -/
theorem universal_pair_monotonicity {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    (hens2 : IsEnsnaring (SimpleGraph.joinK2 G)) :
    IsEnsnaring G ∧ ¬ IsRevolutionary G := by
  let G2 := SimpleGraph.joinK2 G
  have hmain : ∀ s₀ : State n, ∃ P : Nat, IsPeriod G s₀ P ∧
      (∀ v : Fin n, netReplica G s₀ P v = 0) ∧ netStone G s₀ P = 0 := by
    intro s₀
    by_cases hall : ∀ t < 6, ¬ IsPrerefractive G (stepIter G t s₀)
    · rcases all_refract_six_cycle hn G s₀ hall with ⟨h6, hrep6, hst6⟩
      exact ⟨6, ⟨by omega, h6⟩, hrep6, hst6⟩
    · have hex : ∃ t < 6, IsPrerefractive G (stepIter G t s₀) :=
        Classical.byContradiction fun hno => hall fun t ht hpr => hno ⟨t, ht, hpr⟩
      rcases hex with ⟨t₀, _, hpr0⟩
      let s := stepIter G t₀ s₀
      let s' := PairLift.initLift (by omega) s
      have hrel0 : PairLift.Rel G s s' := PairLift.initLift_rel (by omega) G hpr0
      let tr := PairLift.buildTrace hn G hrel0
      have htg2_lt : ∀ m1 m2, m1 < m2 → (tr m1).tg2 < (tr m2).tg2 := by
        intro m1 m2 hlt
        induction hlt with
        | refl => exact PairLift.advanceTrace_tg2_lt hn G (tr m1)
        | step _ ih => exact Nat.lt_trans ih (PairLift.advanceTrace_tg2_lt hn G (tr _))
      have htg_mono : ∀ m1 m2, m1 ≤ m2 → (tr m1).tg ≤ (tr m2).tg := by
        intro m1 m2 hle
        induction hle with
        | refl => exact Nat.le_refl _
        | step _ ih => exact Nat.le_trans ih (PairLift.advanceTrace_tg_le hn G (tr _))
      have hno_k0 : ∀ m1 m2, m1 < m2 → (tr m1).tg = (tr m2).tg →
          netReplica G2 (stepIter G2 (tr m1).tg2 s') ((tr m2).tg2 - (tr m1).tg2) (PairLift.x1 n) =
            -2 * ((m2 - m1 : Nat) : Int) * dirSign (stepIter G (tr m1).tg s).dir := by
        intro m1 m2 hlt heq
        induction hlt with
        | refl =>
          have h1 := PairLift.advanceTrace_k0 hn G (tr m1) heq
          have hm : m1 + 1 - m1 = 1 := by omega
          rw [hm]; simpa using h1
        | @step m hlt' ih =>
          rw [Nat.succ_eq_add_one] at heq ⊢
          have hle1 := htg_mono m1 m (Nat.le_of_lt hlt')
          have hle2 := htg_mono m (m + 1) (Nat.le_succ m)
          have heq1 : (tr m1).tg = (tr m).tg := by omega
          have heq2 : (tr m).tg = (tr (m + 1)).tg := by omega
          have hih := ih heq1
          have hlt_g2 := htg2_lt m1 m hlt'
          have hlt_g2' := htg2_lt m (m + 1) (Nat.lt_succ_self m)
          have hsplit : (tr (m + 1)).tg2 - (tr m1).tg2 =
              ((tr m).tg2 - (tr m1).tg2) + ((tr (m + 1)).tg2 - (tr m).tg2) := by omega
          rw [hsplit, netReplica_add, hih]
          have hb_eq : stepIter G2 ((tr m).tg2 - (tr m1).tg2) (stepIter G2 (tr m1).tg2 s') =
              stepIter G2 (tr m).tg2 s' := by
            rw [← stepIter_add]; congr 1; omega
          rw [hb_eq]
          have hstep := PairLift.advanceTrace_k0 hn G (tr m) heq2
          change netReplica G2 (stepIter G2 (tr m).tg2 s') ((tr (m + 1)).tg2 - (tr m).tg2) (PairLift.x1 n) =
            -2 * dirSign (stepIter G (tr m).tg s).dir at hstep
          rw [hstep, ← heq1]
          have hsub : m + 1 - m1 = (m - m1) + 1 := by
            have : m1 < m := hlt'; omega
          rw [hsub, Int.natCast_succ, Int.mul_add, Int.add_mul]
          have hmul1 : (-2 : Int) * 1 * dirSign (stepIter G (tr m1).tg s).dir =
              -2 * dirSign (stepIter G (tr m1).tg s).dir := by simp
          rw [hmul1]
      rcases exists_period G s with ⟨Ps, hPs_pos, hPs_eq⟩
      rcases exists_period G2 s' with ⟨Ps', hPs'_pos, hPs'_eq⟩
      let enc : Nat → Nat := fun m => ((tr m).tg % Ps) * Ps' + ((tr m).tg2 % Ps')
      have henc_lt : ∀ m ≤ Ps * Ps', enc m < Ps * Ps' := by
        intro m _
        dsimp only [enc]
        have h1 : (tr m).tg % Ps < Ps := Nat.mod_lt _ hPs_pos
        have h2 : (tr m).tg2 % Ps' < Ps' := Nat.mod_lt _ hPs'_pos
        have h3 : ((tr m).tg % Ps + 1) * Ps' ≤ Ps * Ps' := Nat.mul_le_mul_right Ps' h1
        rw [Nat.add_mul, Nat.one_mul] at h3; omega
      have hpig : ∀ (N : Nat) (f : Nat → Nat), (∀ i ≤ N, f i < N) →
          ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
        intro N
        induction N with
        | zero => intro f hf; exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
        | succ N ih =>
          intro f hf
          by_cases hex1 : ∃ i ≤ N, f i = N
          · rcases hex1 with ⟨i₀, hi₀, hfi₀⟩
            by_cases hex2 : ∃ j ≤ N + 1, j ≠ i₀ ∧ f j = N
            · rcases hex2 with ⟨j₀, hj₀, hne, hfj₀⟩
              by_cases hlt : i₀ < j₀
              · exact ⟨i₀, j₀, hlt, hj₀, by rw [hfi₀, hfj₀]⟩
              · exact ⟨j₀, i₀, by omega, by omega, by rw [hfj₀, hfi₀]⟩
            · let g : Nat → Nat := fun k => if k < i₀ then f k else f (k + 1)
              have hg : ∀ k ≤ N, g k < N := by
                intro k hk; dsimp only [g]; split
                · next hlt =>
                  have hlt' := hf k (by omega)
                  have hne : f k ≠ N := fun h => hex2 ⟨k, by omega, by omega, h⟩
                  omega
                · next hge =>
                  have hlt' := hf (k + 1) (by omega)
                  have hne : f (k + 1) ≠ N := fun h => hex2 ⟨k + 1, by omega, by omega, h⟩
                  omega
              rcases ih g hg with ⟨a, b, hab, hb, hgab⟩
              dsimp only [g] at hgab
              split at hgab <;> split at hgab
              · exact ⟨a, b, hab, by omega, hgab⟩
              · exact ⟨a, b + 1, by omega, by omega, hgab⟩
              · omega
              · exact ⟨a + 1, b + 1, by omega, by omega, hgab⟩
          · have hf' : ∀ i ≤ N, f i < N := by
              intro i hi
              have hlt := hf i (by omega)
              have hne : f i ≠ N := fun h => hex1 ⟨i, hi, h⟩
              omega
            rcases ih f hf' with ⟨a, b, hab, hb, hfab⟩
            exact ⟨a, b, hab, by omega, hfab⟩
      rcases hpig (Ps * Ps') enc henc_lt with ⟨m1, m2, hm_lt, _, henc_eq⟩
      have hmod_g2 : (tr m1).tg2 % Ps' = (tr m2).tg2 % Ps' := by
        have h1 := congrArg (· % Ps') henc_eq
        dsimp only [enc] at h1
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_mod, Nat.mod_mod] at h1
        exact h1
      have hmod_g : (tr m1).tg % Ps = (tr m2).tg % Ps := by
        dsimp only [enc] at henc_eq
        rw [hmod_g2] at henc_eq
        have h1 : ((tr m1).tg % Ps) * Ps' = ((tr m2).tg % Ps) * Ps' := by omega
        exact Nat.eq_of_mul_eq_mul_right hPs'_pos h1
      have hstep_mod : ∀ {k : Nat} (G' : SimpleGraph k) (x : State k) (P t : Nat),
          stepIter G' P x = x → stepIter G' t x = stepIter G' (t % P) x := by
        intro k G' x P t hP
        have hdiv : t = (t / P) * P + t % P := by
          have := Nat.div_add_mod t P; rw [Nat.mul_comm] at this; omega
        conv => lhs; rw [hdiv]
        rw [stepIter_add, stepIter_mul_period G' hP (t / P)]
      have ha_eq : stepIter G (tr m1).tg s = stepIter G (tr m2).tg s := by
        rw [hstep_mod G s Ps (tr m1).tg hPs_eq, hmod_g, ← hstep_mod G s Ps (tr m2).tg hPs_eq]
      have hb_eq : stepIter G2 (tr m1).tg2 s' = stepIter G2 (tr m2).tg2 s' := by
        rw [hstep_mod G2 s' Ps' (tr m1).tg2 hPs'_eq, hmod_g2, ← hstep_mod G2 s' Ps' (tr m2).tg2 hPs'_eq]
      let P' := (tr m2).tg2 - (tr m1).tg2
      let Q := (tr m2).tg - (tr m1).tg
      have hP'_pos : 0 < P' := by have := htg2_lt m1 m2 hm_lt; omega
      have hP'_per : IsPeriod G2 (stepIter G2 (tr m1).tg2 s') P' := by
        refine ⟨hP'_pos, ?_⟩
        rw [← stepIter_add]
        have hsum : (tr m1).tg2 + P' = (tr m2).tg2 := by have := htg2_lt m1 m2 hm_lt; omega
        rw [hsum, ← hb_eq]
      have hnet2_zero : ∀ w : Fin (n + 2), netReplica G2 (stepIter G2 (tr m1).tg2 s') P' w = 0 :=
        (isContractible_iff_of_period (by omega) G2 hP'_per).mp (hens2 (stepIter G2 (tr m1).tg2 s'))
      have hst2_zero : netStone G2 (stepIter G2 (tr m1).tg2 s') P' = 0 := by
        have hid := universal_net_identity (by omega) G2 (SimpleGraph.joinK2_isUniversal_left G) hP'_per.2
        rw [hnet2_zero ⟨n, by omega⟩, Int.mul_zero] at hid
        omega
      have hQ_pos : 0 < Q :=
        Classical.byContradiction fun hQ0 => by
          have heq_tg : (tr m1).tg = (tr m2).tg := by
            have := htg_mono m1 m2 (Nat.le_of_lt hm_lt); omega
          have hx1_nz := hno_k0 m1 m2 hm_lt heq_tg
          rw [hnet2_zero (PairLift.x1 n)] at hx1_nz
          cases hdir : (stepIter G (tr m1).tg s).dir <;> simp [dirSign, hdir] at hx1_nz <;> omega
      have hQ_per : IsPeriod G (stepIter G (tr m1).tg s) Q := by
        refine ⟨hQ_pos, ?_⟩
        rw [← stepIter_add]
        have hsum : (tr m1).tg + Q = (tr m2).tg := by
          have := htg_mono m1 m2 (Nat.le_of_lt hm_lt); omega
        rw [hsum, ← ha_eq]
      have hnetG_zero : ∀ z : Fin n, netReplica G (stepIter G (tr m1).tg s) Q z = 0 := by
        intro z
        have h1 := (tr m1).id_z z
        have h2 := (tr m2).id_z z
        have hsum_g : (tr m2).tg = (tr m1).tg + Q := by
          have := htg_mono m1 m2 (Nat.le_of_lt hm_lt); omega
        have hsum_g2 : (tr m2).tg2 = (tr m1).tg2 + P' := by
          have := htg2_lt m1 m2 hm_lt; omega
        have hadd_g : netReplica G s (tr m2).tg z =
            netReplica G s (tr m1).tg z + netReplica G (stepIter G (tr m1).tg s) Q z := by
          rw [hsum_g, netReplica_add]
        have hadd_g2 : netReplica G2 s' (tr m2).tg2 (PairLift.embed z) =
            netReplica G2 s' (tr m1).tg2 (PairLift.embed z) +
            netReplica G2 (stepIter G2 (tr m1).tg2 s') P' (PairLift.embed z) := by
          rw [hsum_g2, netReplica_add]
        have hadd_x1 : netReplica G2 s' (tr m2).tg2 (PairLift.x1 n) =
            netReplica G2 s' (tr m1).tg2 (PairLift.x1 n) +
            netReplica G2 (stepIter G2 (tr m1).tg2 s') P' (PairLift.x1 n) := by
          rw [hsum_g2, netReplica_add]
        have hrank_eq : PairLift.rank (stepIter G2 (tr m2).tg2 s')
              ((stepIter G2 (tr m2).tg2 s').inv (PairLift.embed z)) =
            PairLift.rank (stepIter G2 (tr m1).tg2 s')
              ((stepIter G2 (tr m1).tg2 s').inv (PairLift.embed z)) := by
          rw [← hb_eq]
        change (n : Int) * netReplica G2 s' (tr m1).tg2 (PairLift.embed z) -
          ((n : Int) + 2) * netReplica G s (tr m1).tg z +
          2 * ((PairLift.rank (stepIter G2 (tr m1).tg2 s')
                 ((stepIter G2 (tr m1).tg2 s').inv (PairLift.embed z)) : Int) -
               (PairLift.rank s' (s'.inv (PairLift.embed z)) : Int)) +
          2 * netReplica G2 s' (tr m1).tg2 (PairLift.x1 n) = 0 at h1
        change (n : Int) * netReplica G2 s' (tr m2).tg2 (PairLift.embed z) -
          ((n : Int) + 2) * netReplica G s (tr m2).tg z +
          2 * ((PairLift.rank (stepIter G2 (tr m2).tg2 s')
                 ((stepIter G2 (tr m2).tg2 s').inv (PairLift.embed z)) : Int) -
               (PairLift.rank s' (s'.inv (PairLift.embed z)) : Int)) +
          2 * netReplica G2 s' (tr m2).tg2 (PairLift.x1 n) = 0 at h2
        rw [hrank_eq, hadd_g, hadd_g2, hadd_x1,
            hnet2_zero (PairLift.embed z), hnet2_zero (PairLift.x1 n),
            Int.add_zero, Int.add_zero, Int.mul_add] at h2
        have hmul : ((n : Int) + 2) * netReplica G (stepIter G (tr m1).tg s) Q z = 0 := by omega
        rcases Int.mul_eq_zero.mp hmul with h0 | h0
        · omega
        · exact h0
      have hstG_zero : netStone G (stepIter G (tr m1).tg s) Q = 0 := by
        have h1 := (tr m1).id_st
        have h2 := (tr m2).id_st
        have hsum_g : (tr m2).tg = (tr m1).tg + Q := by
          have := htg_mono m1 m2 (Nat.le_of_lt hm_lt); omega
        have hsum_g2 : (tr m2).tg2 = (tr m1).tg2 + P' := by
          have := htg2_lt m1 m2 hm_lt; omega
        have hadd_g : netStone G s (tr m2).tg =
            netStone G s (tr m1).tg + netStone G (stepIter G (tr m1).tg s) Q := by
          rw [hsum_g, netStone_add]
        have hadd_g2 : netStone G2 s' (tr m2).tg2 =
            netStone G2 s' (tr m1).tg2 + netStone G2 (stepIter G2 (tr m1).tg2 s') P' := by
          rw [hsum_g2, netStone_add]
        have hadd_x1 : netReplica G2 s' (tr m2).tg2 (PairLift.x1 n) =
            netReplica G2 s' (tr m1).tg2 (PairLift.x1 n) +
            netReplica G2 (stepIter G2 (tr m1).tg2 s') P' (PairLift.x1 n) := by
          rw [hsum_g2, netReplica_add]
        have hrank_eq : PairLift.rank (stepIter G2 (tr m2).tg2 s')
              (stepIter G2 (tr m2).tg2 s').stone =
            PairLift.rank (stepIter G2 (tr m1).tg2 s')
              (stepIter G2 (tr m1).tg2 s').stone := by
          rw [← hb_eq]
        change (n : Int) * netStone G2 s' (tr m1).tg2 -
          ((n : Int) + 2) * netStone G s (tr m1).tg +
          2 * ((PairLift.rank (stepIter G2 (tr m1).tg2 s')
                 (stepIter G2 (tr m1).tg2 s').stone : Int) -
               (PairLift.rank s' s'.stone : Int)) +
          2 * netReplica G2 s' (tr m1).tg2 (PairLift.x1 n) = 0 at h1
        change (n : Int) * netStone G2 s' (tr m2).tg2 -
          ((n : Int) + 2) * netStone G s (tr m2).tg +
          2 * ((PairLift.rank (stepIter G2 (tr m2).tg2 s')
                 (stepIter G2 (tr m2).tg2 s').stone : Int) -
               (PairLift.rank s' s'.stone : Int)) +
          2 * netReplica G2 s' (tr m2).tg2 (PairLift.x1 n) = 0 at h2
        rw [hrank_eq, hadd_g, hadd_g2, hadd_x1, hst2_zero, hnet2_zero (PairLift.x1 n),
            Int.add_zero, Int.add_zero, Int.mul_add] at h2
        have hmul : ((n : Int) + 2) * netStone G (stepIter G (tr m1).tg s) Q = 0 := by omega
        rcases Int.mul_eq_zero.mp hmul with h0 | h0
        · omega
        · exact h0
      have hshift : stepIter G (tr m1).tg s = stepIter G (t₀ + (tr m1).tg) s₀ := by
        dsimp only [s]; rw [stepIter_add]
      have hQ_s0 : stepIter G Q s₀ = s₀ := by
        have h := hQ_per.2
        rw [hshift, ← stepIter_add, Nat.add_comm, stepIter_add] at h
        exact stepIter_inj G _ h
      refine ⟨Q, ⟨hQ_pos, hQ_s0⟩, ?_, ?_⟩
      · intro v
        have := netReplica_stepIter_period G hQ_s0 (t₀ + (tr m1).tg) v
        rw [← hshift] at this
        rw [← this]; exact hnetG_zero v
      · have := netStone_stepIter_period G hQ_s0 (t₀ + (tr m1).tg)
        rw [← hshift] at this
        rw [← this]; exact hstG_zero
  constructor
  · intro s₀
    rcases hmain s₀ with ⟨P, hP, hrep, _⟩
    exact (isContractible_iff_of_period (by omega) G hP).mpr hrep
  · rintro ⟨_, s₀, Q, hQ, hstone_nz⟩
    rcases hmain s₀ with ⟨P, hP, _, hstP⟩
    have h1 := netStone_mul_period G hP.2 Q
    have h2 := netStone_mul_period G hQ.2 P
    rw [Nat.mul_comm] at h1
    rw [hstP, Int.mul_zero] at h1
    have hmul : (P : Int) * netStone G s₀ Q = 0 := by rw [← h2, h1]
    have hP0 : (P : Int) ≠ 0 := by have := hP.1; omega
    have hstQ : netStone G s₀ Q = 0 := by
      rcases Int.mul_eq_zero.mp hmul with h0 | h0
      · exact absurd h0 hP0
      · exact h0
    unfold windingStone at hstone_nz
    rw [hstQ, Int.zero_ediv] at hstone_nz
    exact hstone_nz rfl

/-- **Corollary of Theorem 2 (Parity Monotonicity for `compl_n(H)`)**:
For `m ≤ n` and `3 ≤ n`, if `compl_{n+2}(H)` is ensnaring then `compl_n(H)` is ensnaring
and non-revolutionary. -/
theorem complN_parity_monotonicity {m n : Nat} (hmn : m ≤ n) (hn : 3 ≤ n) (H : SimpleGraph m)
    (h : IsEnsnaring (SimpleGraph.complN m (n + 2) H)) :
    IsEnsnaring (SimpleGraph.complN m n H) ∧ ¬ IsRevolutionary (SimpleGraph.complN m n H) := by
  rw [SimpleGraph.complN_add_two_eq_joinK2 hmn H] at h
  exact universal_pair_monotonicity hn (SimpleGraph.complN m n H) h

/-- Inductive contrapositive of Parity Monotonicity: if `compl_n(H)` is not ensnaring
(`m ≤ n`, `3 ≤ n`), then `compl_{n + 2k}(H)` is not ensnaring for every `k : Nat`. -/
theorem complN_not_ensnaring_add_even {m n : Nat} (hmn : m ≤ n) (hn : 3 ≤ n) (H : SimpleGraph m)
    (h : ¬ IsEnsnaring (SimpleGraph.complN m n H)) (k : Nat) :
    ¬ IsEnsnaring (SimpleGraph.complN m (n + 2 * k) H) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro hens
    have heq : n + 2 * (k + 1) = (n + 2 * k) + 2 := by omega
    rw [heq] at hens
    exact ih (complN_parity_monotonicity (by omega) (by omega) H hens).1

end Billiards.ToricRefraction
