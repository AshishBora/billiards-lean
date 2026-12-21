/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.ToricRefraction.UniversalVertex

/-!
# Theorem 5: Disproof of Defant–Liu Conjecture 9.1 via the Spider Tree `S(2, 2, 2)`

Defant & Liu (2025, `arXiv:2502.06013`, Conjecture 9.1) conjectured that for every `m`-vertex
tree `T` and every even `n > m`, `compl_n(T)` is ensnaring iff `m` is odd.

This file disproves Conjecture 9.1 completely:
1. Defines the 7-vertex spider tree `spider222 = S(2, 2, 2)` on `Fin 7` (edges `{01, 02, 03, 14, 25, 36}`)
   and proves it is a connected, acyclic 7-vertex tree (`spider222_connected`, `spider222_acyclic`).
2. Pure kernel-verified (`rfl`, NO `native_decide` / NO `ofReduceBool`) certification of the
   132-step non-contractible orbit of `compl_8(S(2, 2, 2))` starting from
   `D₀ = ((0, 1, 2, 4, 5, 3, 6, 7), stone = 0, dir = true)`, with exact winding vector
   `(-1, 1, 1, -1, 1, 1, -1, -1)` and stone winding `3`.
3. Lifts via Theorem 2 (`complN_not_ensnaring_add_even`) to prove that `compl_n(S(2, 2, 2))`
   is **not ensnaring for every even `n ≥ 8`** (`disproof_conjecture_9_1`).
-/

namespace Billiards.ToricRefraction.SpiderDisproof

/-! ### The 7-Vertex Spider Tree `S(2, 2, 2)` -/

/-- Adjacency relation for the 7-vertex spider tree `S(2, 2, 2)` with center `0`,
inner leg vertices `1, 2, 3`, and leaves `4, 5, 6` (edges `0-1-4`, `0-2-5`, `0-3-6`). -/
def spider222Adj (u v : Fin 7) : Bool :=
  (u.val == 0 && (v.val == 1 || v.val == 2 || v.val == 3)) ||
  (v.val == 0 && (u.val == 1 || u.val == 2 || u.val == 3)) ||
  (u.val == 1 && v.val == 4) || (u.val == 4 && v.val == 1) ||
  (u.val == 2 && v.val == 5) || (u.val == 5 && v.val == 2) ||
  (u.val == 3 && v.val == 6) || (u.val == 6 && v.val == 3)

/-- The 7-vertex spider tree `S(2, 2, 2)` as a `SimpleGraph 7`. -/
def spider222 : SimpleGraph 7 where
  adj := spider222Adj
  symm := by decide
  loopless := by decide

/-- `spider222` is connected: every vertex `v : Fin 7` reaches `0` in at most 2 edges. -/
theorem spider222_connected (v : Fin 7) :
    v = ⟨0, by omega⟩ ∨
    spider222.adj v ⟨0, by omega⟩ = true ∨
    ∃ u : Fin 7, spider222.adj v u = true ∧ spider222.adj u ⟨0, by omega⟩ = true := by
  revert v; decide

private theorem nodup_getElem_inj {α : Type} {L : List α} (h : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (heq : L[i]'hi = L[j]'hj) : i = j := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) h.1
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) h.1
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- `spider222` is acyclic: no list of `≥ 3` pairwise distinct vertices forms a cycle in `spider222`. -/
theorem spider222_acyclic (L : List (Fin 7)) (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hcyc : ∀ i : Nat, (hi : i < L.length) →
      spider222.adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) = true) :
    False := by
  -- Every vertex in a simple cycle of length ≥ 3 must have at least 2 distinct neighbors in `L`.
  -- In `spider222`, every vertex `v ≠ 0` has at most 1 neighbor outside `{4, 5, 6}`, while
  -- `{4, 5, 6}` each have degree 1!
  have hdeg_two : ∀ (i : Nat) (hi : i < L.length),
      ∃ a b : Fin 7, a ≠ b ∧
        spider222.adj (L[i]'hi) a = true ∧ spider222.adj (L[i]'hi) b = true ∧
        a ∈ L ∧ b ∈ L := by
    intro i hi
    let nxtIdx := (i + 1) % L.length
    let prvIdx := (i + L.length - 1) % L.length
    have hnxt_lt : nxtIdx < L.length := Nat.mod_lt _ (by omega)
    have hprv_lt : prvIdx < L.length := Nat.mod_lt _ (by omega)
    have hne_idx : nxtIdx ≠ prvIdx := by
      dsimp only [nxtIdx, prvIdx]
      by_cases hi0 : i = 0
      · rw [hi0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases htop : i + 1 < L.length
        · rw [Nat.mod_eq_of_lt htop]
          have h1 : i + L.length - 1 = L.length + (i - 1) := by omega
          have hlt2 : i - 1 < L.length := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]; omega
        · have heq : i + 1 = L.length := by omega
          rw [heq, Nat.mod_self]
          have h1 : i + L.length - 1 = L.length + (i - 1) := by omega
          have hlt2 : i - 1 < L.length := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]; omega
    have hne_val : (L[nxtIdx]'hnxt_lt) ≠ (L[prvIdx]'hprv_lt) := by
      intro heq
      exact hne_idx (nodup_getElem_inj hnodup hnxt_lt hprv_lt heq)
    have hadj_nxt : spider222.adj (L[i]'hi) (L[nxtIdx]'hnxt_lt) = true := hcyc i hi
    have hprv_succ : (prvIdx + 1) % L.length = i := by
      dsimp only [prvIdx]
      by_cases hi0 : i = 0
      · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)]
        have h1 : L.length - 1 + 1 = L.length := by omega
        rw [h1, Nat.mod_self]
      · have h1 : i + L.length - 1 = L.length + (i - 1) := by omega
        have hlt2 : i - 1 < L.length := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        have h2 : i - 1 + 1 = i := by omega
        rw [h2, Nat.mod_eq_of_lt hi]
    have hadj_prv : spider222.adj (L[i]'hi) (L[prvIdx]'hprv_lt) = true := by
      rw [spider222.symm]
      have h1 := hcyc prvIdx hprv_lt
      simpa [hprv_succ] using h1
    exact ⟨L[nxtIdx]'hnxt_lt, L[prvIdx]'hprv_lt, hne_val, hadj_nxt, hadj_prv,
           List.getElem_mem hnxt_lt, List.getElem_mem hprv_lt⟩
  -- No leaf `{4, 5, 6}` can appear in `L` (each has degree 1 in `spider222`):
  have hno_leaf : ∀ v ∈ L, v.val ≠ 4 ∧ v.val ≠ 5 ∧ v.val ≠ 6 := by
    intro v hv
    rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
    rcases hdeg_two i hi with ⟨a, b, hab, ha, hb, _, _⟩
    have hcheck : ∀ x a b : Fin 7, a ≠ b →
        spider222.adj x a = true → spider222.adj x b = true →
        x.val ≠ 4 ∧ x.val ≠ 5 ∧ x.val ≠ 6 := by decide
    exact hcheck _ a b hab ha hb
  -- Consequently, no vertex `{1, 2, 3}` can appear in `L` either (its only non-leaf neighbor is `0`):
  have hno_mid : ∀ v ∈ L, v.val ≠ 1 ∧ v.val ≠ 2 ∧ v.val ≠ 3 := by
    intro v hv
    rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
    rcases hdeg_two i hi with ⟨a, b, hab, ha, hb, haL, hbL⟩
    have hla := hno_leaf a haL
    have hlb := hno_leaf b hbL
    have hcheck : ∀ x a b : Fin 7, a ≠ b →
        spider222.adj x a = true → spider222.adj x b = true →
        (a.val ≠ 4 ∧ a.val ≠ 5 ∧ a.val ≠ 6) →
        (b.val ≠ 4 ∧ b.val ≠ 5 ∧ b.val ≠ 6) →
        x.val ≠ 1 ∧ x.val ≠ 2 ∧ x.val ≠ 3 := by decide
    exact hcheck _ a b hab ha hb hla hlb
  -- Therefore every vertex in `L` must equal `0`, contradicting `L.length ≥ 3` and `L.Nodup`!
  have h0_eq : (L[0]'(by omega)).val = 0 := by
    have h1 := hno_leaf (L[0]'(by omega)) (List.getElem_mem (by omega))
    have h2 := hno_mid (L[0]'(by omega)) (List.getElem_mem (by omega))
    have hlt := (L[0]'(by omega)).isLt; omega
  have h1_eq : (L[1]'(by omega)).val = 0 := by
    have h1 := hno_leaf (L[1]'(by omega)) (List.getElem_mem (by omega))
    have h2 := hno_mid (L[1]'(by omega)) (List.getElem_mem (by omega))
    have hlt := (L[1]'(by omega)).isLt; omega
  have heq01 : (L[0]'(by omega)) = (L[1]'(by omega)) := Fin.ext (h0_eq.trans h1_eq.symm)
  have hidx := nodup_getElem_inj hnodup (by omega : 0 < L.length) (by omega : 1 < L.length) heq01
  omega

/-! ### Fast Pure-Kernel 132-Step Orbit Verification on `compl_8(S(2, 2, 2))` -/

/-- The 8-vertex graph `compl_8(S(2, 2, 2))`. -/
def G8 : SimpleGraph 8 := SimpleGraph.complN 7 8 spider222

/-- Lightweight concrete state on `Fin 8` (flat list of length 8) for instant kernel reduction. -/
structure FastState8 where
  pos : List (Fin 8)
  stone : Fin 8
  dir : Bool
  deriving DecidableEq

/-- Lookup helper for `FastState8`. -/
def fastGet (l : List (Fin 8)) (i : Fin 8) : Fin 8 :=
  l.getD i.val ⟨0, by omega⟩

/-- One step of `Θ_{G8}` on `FastState8`, returning the next state, replica deltas, and stone delta. -/
def fastStep8 (fs : FastState8) : FastState8 :=
  let j := fs.stone
  let k := shiftPos j fs.dir
  let a := fastGet fs.pos j
  let b := fastGet fs.pos k
  let pos' := (fs.pos.set j.val b).set k.val a
  if G8.adj a b then
    { pos := pos', stone := j, dir := !fs.dir }
  else
    { pos := pos', stone := k, dir := fs.dir }

/-- Run `t` steps of `fastStep8`, accumulating `netReplica` (as a length-8 `List Int`) and `netStone`. -/
def fastRun8 : Nat → FastState8 → List Int → Int → FastState8 × List Int × Int
  | 0, fs, reps, st => (fs, reps, st)
  | t + 1, fs, reps, st =>
    let j := fs.stone
    let k := shiftPos j fs.dir
    let a := fastGet fs.pos j
    let b := fastGet fs.pos k
    let sgn := dirSign fs.dir
    let reps1 := reps.set a.val (reps.getD a.val 0 + sgn)
    let reps2 := reps1.set b.val (reps1.getD b.val 0 - sgn)
    let st' := if G8.adj a b then st else st + sgn
    fastRun8 t (fastStep8 fs) reps2 st'

/-- Representation invariant linking `s : State 8` and `fs : FastState8`. -/
def Matches8 (s : State 8) (fs : FastState8) : Prop :=
  fs.pos.length = 8 ∧
  (∀ i : Fin 8, fastGet fs.pos i = s.pos i) ∧
  fs.stone = s.stone ∧
  fs.dir = s.dir

private theorem getD_set_eq {α : Type} (l : List α) (i j : Nat) (x d : α) (hj : j < l.length) :
    (l.set j x).getD i d = if i = j then x else l.getD i d := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons hd tl ih =>
    cases j with
    | zero =>
      cases i with
      | zero => simp [List.set, List.getD]
      | succ i' => simp [List.set, List.getD]
    | succ j' =>
      cases i with
      | zero => simp [List.set, List.getD]
      | succ i' =>
        simp only [List.set, List.getD, List.getElem?_cons_succ]
        have hj' : j' < tl.length := by simpa using hj
        have h := ih i' j' hj'
        simp only [List.getD] at h
        rw [h]
        by_cases heq : i' = j' <;> simp [heq]

theorem fastStep8_matches {s : State 8} {fs : FastState8} (h : Matches8 s fs) :
    Matches8 (refractStep G8 s) (fastStep8 fs) := by
  rcases h with ⟨hlen, hget, hst, hdir⟩
  have hne : shiftPos s.stone s.dir ≠ s.stone := shiftPos_ne_self (by omega) s.stone s.dir
  have hne_val : (shiftPos s.stone s.dir).val ≠ s.stone.val := fun he => hne (Fin.ext he)
  have hlen1 : (fs.pos.set fs.stone.val (fastGet fs.pos (shiftPos fs.stone fs.dir))).length = 8 := by
    rw [List.length_set, hlen]
  have hlen2 : ((fs.pos.set fs.stone.val (fastGet fs.pos (shiftPos fs.stone fs.dir))).set
      (shiftPos fs.stone fs.dir).val (fastGet fs.pos fs.stone)).length = 8 := by
    rw [List.length_set, hlen1]
  have hpos_eq : ∀ i : Fin 8,
      fastGet ((fs.pos.set fs.stone.val (fastGet fs.pos (shiftPos fs.stone fs.dir))).set
        (shiftPos fs.stone fs.dir).val (fastGet fs.pos fs.stone)) i =
      State.swapAt s.pos s.stone (shiftPos s.stone s.dir) i := by
    intro i
    change ((fs.pos.set fs.stone.val (fastGet fs.pos (shiftPos fs.stone fs.dir))).set
      (shiftPos fs.stone fs.dir).val (fastGet fs.pos fs.stone)).getD i.val ⟨0, by omega⟩ = _
    rw [getD_set_eq _ i.val (shiftPos fs.stone fs.dir).val _ _ (by rw [hlen1]; exact (shiftPos _ _).isLt)]
    rw [getD_set_eq _ i.val fs.stone.val _ _ (by rw [hlen]; exact fs.stone.isLt)]
    change (if i.val = (shiftPos fs.stone fs.dir).val then fastGet fs.pos fs.stone
      else if i.val = fs.stone.val then fastGet fs.pos (shiftPos fs.stone fs.dir)
      else fastGet fs.pos i) = _
    rw [hget, hget, hget, hst, hdir]
    unfold State.swapAt
    by_cases hi1 : i = s.stone
    · subst hi1; simp [Ne.symm hne_val]
    · have hi1_v : i.val ≠ s.stone.val := fun he => hi1 (Fin.ext he)
      by_cases hi2 : i = shiftPos s.stone s.dir
      · subst hi2; simp [hi1]
      · have hi2_v : i.val ≠ (shiftPos s.stone s.dir).val := fun he => hi2 (Fin.ext he)
        simp [hi1, hi2, hi1_v, hi2_v]
  have hadj_eq : G8.adj (fastGet fs.pos fs.stone) (fastGet fs.pos (shiftPos fs.stone fs.dir)) =
      G8.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) := by
    rw [hget, hget, hst, hdir]
  cases ha : G8.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir))
  · have ha' : G8.adj (fastGet fs.pos fs.stone) (fastGet fs.pos (shiftPos fs.stone fs.dir)) = false := by
      rw [hadj_eq, ha]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fastStep8; simp [ha', hlen2]
    · intro i; unfold fastStep8; simp only [ha', Bool.false_eq_true, ↓reduceIte]
      rw [refractStep_pos]; exact hpos_eq i
    · unfold fastStep8; simp only [ha', Bool.false_eq_true, ↓reduceIte]
      rw [refractStep_stone_of_false G8 s ha, hst, hdir]
    · unfold fastStep8; simp only [ha', Bool.false_eq_true, ↓reduceIte]
      rw [refractStep_dir_of_false G8 s ha, hdir]
  · have ha' : G8.adj (fastGet fs.pos fs.stone) (fastGet fs.pos (shiftPos fs.stone fs.dir)) = true := by
      rw [hadj_eq, ha]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fastStep8; simp [ha', hlen2]
    · intro i; unfold fastStep8; simp only [ha', ↓reduceIte]
      rw [refractStep_pos]; exact hpos_eq i
    · unfold fastStep8; simp only [ha', ↓reduceIte]
      rw [refractStep_stone_of_true G8 s ha, hst]
    · unfold fastStep8; simp only [ha', ↓reduceIte]
      rw [refractStep_dir_of_true G8 s ha, hdir]

theorem fastRun8_sound (t : Nat) (s : State 8) (fs : FastState8)
    (reps : List Int) (st : Int)
    (hmatch : Matches8 s fs) (hreps_len : reps.length = 8) :
    let res := fastRun8 t fs reps st
    Matches8 (stepIter G8 t s) res.1 ∧
    (∀ v : Fin 8, res.2.1.getD v.val 0 = reps.getD v.val 0 + netReplica G8 s t v) ∧
    res.2.2 = st + netStone G8 s t := by
  induction t generalizing s fs reps st with
  | zero =>
    refine ⟨hmatch, fun v => by simp [fastRun8], by simp [fastRun8]⟩
  | succ t ih =>
    have hmatch' := fastStep8_matches hmatch
    rcases hmatch with ⟨hlen, hget, hst, hdir⟩
    have hne : shiftPos s.stone s.dir ≠ s.stone := shiftPos_ne_self (by omega) s.stone s.dir
    have hab : s.pos (shiftPos s.stone s.dir) ≠ s.pos s.stone := fun he => hne (s.pos_inj he)
    let a := fastGet fs.pos fs.stone
    let b := fastGet fs.pos (shiftPos fs.stone fs.dir)
    have ha_eq : a = s.pos s.stone := by dsimp only [a]; rw [hget, hst]
    have hb_eq : b = s.pos (shiftPos s.stone s.dir) := by dsimp only [b]; rw [hget, hst, hdir]
    let reps1 := reps.set a.val (reps.getD a.val 0 + dirSign fs.dir)
    let reps2 := reps1.set b.val (reps1.getD b.val 0 - dirSign fs.dir)
    let st' := if G8.adj a b then st else st + dirSign fs.dir
    have hlen1 : reps1.length = 8 := by rw [List.length_set, hreps_len]
    have hlen2 : reps2.length = 8 := by rw [List.length_set, hlen1]
    have hih := ih (refractStep G8 s) (fastStep8 fs) reps2 st' hmatch' hlen2
    refine ⟨hih.1, fun v => ?_, ?_⟩
    · have hv := hih.2.1 v
      change (fastRun8 t (fastStep8 fs) reps2 st').2.1.getD v.val 0 = _
      rw [hv]
      have hrep2_v : reps2.getD v.val 0 = reps.getD v.val 0 + replicaDelta s v := by
        dsimp only [reps2, reps1]
        rw [getD_set_eq _ v.val b.val _ _ (by rw [hlen1]; exact b.isLt)]
        rw [getD_set_eq _ v.val a.val _ _ (by rw [hreps_len]; exact a.isLt)]
        rw [getD_set_eq _ b.val a.val _ _ (by rw [hreps_len]; exact a.isLt)]
        rw [ha_eq, hb_eq, hdir]
        unfold replicaDelta
        by_cases hva : v = s.pos s.stone
        · subst hva
          have hba_v : (s.pos (shiftPos s.stone s.dir)).val ≠ (s.pos s.stone).val :=
            fun he => hab (Fin.ext he)
          simp [Ne.symm hba_v]
        · have hva_v : v.val ≠ (s.pos s.stone).val := fun he => hva (Fin.ext he)
          by_cases hvb : v = s.pos (shiftPos s.stone s.dir)
          · subst hvb
            simp [hva, hva_v]; omega
          · have hvb_v : v.val ≠ (s.pos (shiftPos s.stone s.dir)).val := fun he => hvb (Fin.ext he)
            simp [hva, hvb, hva_v, hvb_v]
      rw [hrep2_v]; simp only [netReplica]; omega
    · have hst_ih := hih.2.2
      change (fastRun8 t (fastStep8 fs) reps2 st').2.2 = _
      rw [hst_ih]
      have hst'_eq : st' = st + stoneDelta G8 s := by
        dsimp only [st']; rw [ha_eq, hb_eq, hdir]; unfold stoneDelta
        by_cases h : G8.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true <;> simp [h]
      rw [hst'_eq]; simp only [netStone]; omega

/-- Explicit initial stone diagram `D₀ = ((0, 1, 2, 4, 5, 3, 6, 7), stone = 0, dir = true)`. -/
def initPos8List : List (Fin 8) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
   ⟨5, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]

def initInv8List : List (Fin 8) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩,
   ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩]

def spiderInitFast : FastState8 :=
  { pos := initPos8List, stone := ⟨0, by omega⟩, dir := true }

def spiderInitState : State 8 where
  pos i := fastGet initPos8List i
  inv v := fastGet initInv8List v
  left_inv := by decide
  right_inv := by decide
  stone := ⟨0, by omega⟩
  dir := true

theorem spiderInit_matches : Matches8 spiderInitState spiderInitFast :=
  ⟨rfl, fun _ => rfl, rfl, rfl⟩

/-- **Pure kernel-verified 132-step computation** (uses `rfl`, ZERO `native_decide` / `ofReduceBool`):
starting from `D₀`, `Θ_{compl_8(S(2,2,2))}^[132](D₀) = D₀` with net replica vector
`[-8, 8, 8, -8, 8, 8, -8, -8]` (winding vector `(-1, 1, 1, -1, 1, 1, -1, -1)`) and
net stone displacement `24` (stone winding `3`). -/
theorem fastRun8_add (a b : Nat) (fs : FastState8) (reps : List Int) (st : Int) :
    fastRun8 (a + b) fs reps st =
      let r := fastRun8 a fs reps st
      fastRun8 b r.1 r.2.1 r.2.2 := by
  induction a generalizing fs reps st with
  | zero => simp [fastRun8]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih _ _ _

set_option maxRecDepth 8000 in
theorem spider8_orbit_cert :
    fastRun8 132 spiderInitFast [0, 0, 0, 0, 0, 0, 0, 0] 0 =
      (spiderInitFast, [-8, 8, 8, -8, 8, 8, -8, -8], 24) := by
  decide

theorem spider8_period_132 : IsPeriod G8 spiderInitState 132 := by
  refine ⟨by omega, ?_⟩
  have h := (fastRun8_sound 132 spiderInitState spiderInitFast
    [0, 0, 0, 0, 0, 0, 0, 0] 0 spiderInit_matches rfl).1
  rw [spider8_orbit_cert] at h
  rcases h with ⟨_, hget, hst, hdir⟩
  apply State.ext
  · funext i; exact (hget i).symm
  · exact hst.symm
  · exact hdir.symm

theorem spider8_netReplica_7 : netReplica G8 spiderInitState 132 ⟨7, by omega⟩ = -8 := by
  have h := (fastRun8_sound 132 spiderInitState spiderInitFast
    [0, 0, 0, 0, 0, 0, 0, 0] 0 spiderInit_matches rfl).2.1 ⟨7, by omega⟩
  rw [spider8_orbit_cert] at h
  simpa [List.getD] using h.symm

theorem spider8_windingStone : windingStone G8 spiderInitState 132 = 3 := by
  have h := (fastRun8_sound 132 spiderInitState spiderInitFast
    [0, 0, 0, 0, 0, 0, 0, 0] 0 spiderInit_matches rfl).2.2
  rw [spider8_orbit_cert] at h
  unfold windingStone
  have hnet : netStone G8 spiderInitState 132 = 24 := by simpa using h.symm
  rw [hnet]; rfl

theorem spider8_not_ensnaring : ¬ IsEnsnaring (SimpleGraph.complN 7 8 spider222) :=
  not_isEnsnaring_of_period (by omega) G8 spiderInitState 132 spider8_period_132
    ⟨7, by omega⟩ (by rw [spider8_netReplica_7]; decide)

/-- **Theorem 5 (Disproof of Defant–Liu Conjecture 9.1)**:
For every even integer `n ≥ 8` (written `8 + 2 * k`), `compl_n(S(2, 2, 2))` is **not ensnaring**.
Since `S(2, 2, 2)` is a 7-vertex tree (`7` odd), this disproves Conjecture 9.1 of Defant–Liu (2025). -/
theorem disproof_conjecture_9_1 (k : Nat) :
    ¬ IsEnsnaring (SimpleGraph.complN 7 (8 + 2 * k) spider222) :=
  complN_not_ensnaring_add_even (by omega) (by omega) spider222 spider8_not_ensnaring k

end Billiards.ToricRefraction.SpiderDisproof
