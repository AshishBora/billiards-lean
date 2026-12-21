import Billiards.ToricRefraction.Defs
import Billiards.ToricRefraction.UniversalVertex
import Billiards.ToricRefraction.NonEnsnaringCriteria

namespace Billiards.ToricRefraction

/-!
# Complete Characterization of `compl_n(K_m - e)`, Orbit Spectrum, & Disproof of Conjecture 8.3

This module proves **Theorem 4**:
1. For all `m ≥ 3` and `n ≥ m`, `compl_n(K_m - e)` is ensnaring if and only if
   - `m ∈ {3, 4}` and `n - m` is odd, OR
   - `m ≥ 5` and `n = m + 1`.
2. For all `m ≥ 3`, the exact set of minimal orbit sizes of `compl_{m+1}(K_m - e)` is
   `{6 + 2 * s * (m + 3) | 0 ≤ s ≤ m - 2}`.
3. For every `m ≥ 5`, `H = K_m - e` disproves Defant–Liu Conjecture 8.3:
   `compl_{m+1}(K_m - e)` is ensnaring while `compl_n(K_m - e)` is not ensnaring for all `n ≥ m + 2`.
-/

/-! ### Section 1: Definition of `K_m - e` and Basic Adjacency Properties -/

/-- The complete graph on `Fin m` minus the single edge `{0, 1}`. -/
def KmMinusE (m : Nat) : SimpleGraph m where
  adj u v := u != v && !((u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0))
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u != v) = true := bne_iff_ne.mpr h
      have h2 : (v != u) = true := bne_iff_ne.mpr (Ne.symm h)
      simp only [h1, h2, Bool.true_and]
      congr 1
      cases (u.val == 0) <;> cases (v.val == 1) <;> cases (u.val == 1) <;> cases (v.val == 0) <;> rfl
  loopless u := by simp

theorem complN_KmMinusE_adj {m n : Nat} (u v : Fin n) (hne : u ≠ v) :
    (SimpleGraph.complN m n (KmMinusE m)).adj u v = true ↔
      m ≤ u.val ∨ m ≤ v.val ∨ (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) := by
  unfold SimpleGraph.complN KmMinusE
  dsimp only
  rw [if_neg hne]
  by_cases hu : u.val < m
  · by_cases hv : v.val < m
    · rw [dif_pos hu, dif_pos hv]
      have hne' : (⟨u.val, hu⟩ : Fin m) ≠ ⟨v.val, hv⟩ := fun h => hne (Fin.ext (by
        have := congrArg Fin.val h; exact this))
      have hbne' : ((⟨u.val, hu⟩ : Fin m) != ⟨v.val, hv⟩) = true := bne_iff_ne.mpr hne'
      rw [hbne', Bool.true_and, Bool.not_not]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · intro h; exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · omega
        · omega
        · exact h
    · rw [dif_pos hu, dif_neg hv]; simp; omega
  · rw [dif_neg hu]; simp; omega

theorem complN_KmMinusE_adj_false {m n : Nat} (u v : Fin n) (hne : u ≠ v) :
    (SimpleGraph.complN m n (KmMinusE m)).adj u v = false ↔
      u.val < m ∧ v.val < m ∧ ¬ (u.val = 0 ∧ v.val = 1) ∧ ¬ (u.val = 1 ∧ v.val = 0) := by
  have h := complN_KmMinusE_adj (m := m) (n := n) u v hne
  cases hc : (SimpleGraph.complN m n (KmMinusE m)).adj u v
  · simp only [hc, Bool.false_eq_true, false_iff] at h
    constructor
    · intro _; refine ⟨?_, ?_, ?_, ?_⟩
      · exact Classical.byContradiction fun hge => h (Or.inl (by omega))
      · exact Classical.byContradiction fun hge => h (Or.inr (Or.inl (by omega)))
      · intro h01; exact h (Or.inr (Or.inr (Or.inl h01)))
      · intro h10; exact h (Or.inr (Or.inr (Or.inr h10)))
    · intro _; rfl
  · simp only [hc, true_iff] at h
    constructor
    · intro h'; cases h'
    · rintro ⟨hu, hv, h01, h10⟩
      rcases h with h | h | h | h
      · omega
      · omega
      · exact absurd h h01
      · exact absurd h h10

theorem complN_KmMinusE_adj_01 {m n : Nat} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (SimpleGraph.complN m n (KmMinusE m)).adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by
  rw [complN_KmMinusE_adj _ _ (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem complN_KmMinusE_adj_10 {m n : Nat} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (SimpleGraph.complN m n (KmMinusE m)).adj ⟨1, by omega⟩ ⟨0, by omega⟩ = true := by
  rw [SimpleGraph.symm]; exact complN_KmMinusE_adj_01 hm hmn

/-! ### Section 2: Easy Non-Ensnaring Cases -/

/-- Case `n = m` (`m ≥ 3`): vertex `2` has degree `0` in `compl_m(K_m - e)`, so it drifts
monotonically forever and `compl_m(K_m - e)` is not ensnaring. -/
theorem compl_KmMinusE_n_eq_m_not_ensnaring {m : Nat} (hm : 3 ≤ m) :
    ¬ IsEnsnaring (SimpleGraph.complN m m (KmMinusE m)) := by
  let G := SimpleGraph.complN m m (KmMinusE m)
  let v2 : Fin m := ⟨2, by omega⟩
  have hv2_iso : ∀ w : Fin m, G.adj v2 w = false := by
    intro w
    by_cases h : v2 = w
    · subst h; exact G.loopless v2
    · rw [complN_KmMinusE_adj_false v2 w h]
      refine ⟨by dsimp [v2]; omega, w.isLt, by dsimp [v2]; omega, by dsimp [v2]; omega⟩
  let s0 : State m :=
    { pos := id, inv := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      stone := v2, dir := true }
  have htrace : ∀ t : Nat,
      (stepIter G t s0).dir = true ∧
      (stepIter G t s0).pos (stepIter G t s0).stone = v2 ∧
      netReplica G s0 t v2 = (t : Int) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨hdir, hpos, hnet⟩
      let st := stepIter G t s0
      have hadj : G.adj (st.pos st.stone) (st.pos (shiftPos st.stone st.dir)) = false := by
        rw [hpos]; exact hv2_iso _
      have hst_next : stepIter G (t + 1) s0 = refractStep G st := by
        rw [stepIter_add]; rfl
      have hne : shiftPos st.stone st.dir ≠ st.stone := shiftPos_ne_self (by omega) _ _
      refine ⟨?_, ?_, ?_⟩
      · rw [hst_next, refractStep_dir_of_false G st hadj, hdir]
      · rw [hst_next, refractStep_stone_of_false G st hadj, refractStep_pos]
        unfold State.swapAt; rw [if_neg hne, if_pos rfl, hpos]
      · rw [netReplica_add, hnet, show netReplica G st 1 v2 = replicaDelta st v2 from by
          simp [netReplica]]
        unfold replicaDelta
        rw [if_pos hpos.symm, hdir]
        simp [dirSign]
  intro hens
  rcases exists_period G s0 with ⟨P, hPpos, hP⟩
  have h0 : netReplica G s0 P v2 = 0 :=
    (isContractible_iff_of_period (by omega) G ⟨hPpos, hP⟩).mp (hens s0) v2
  have hPval := (htrace P).2.2
  omega

/-- Case `n - m ≥ 2` even (`m ≥ 3`): vertex `2` is universal in `K_m - e`, so Theorem 3(a)
applies immediately. -/
theorem compl_KmMinusE_even_gap_not_ensnaring {m : Nat} (hm : 3 ≤ m) (r : Nat) :
    ¬ IsEnsnaring (SimpleGraph.complN m (m + 2 + 2 * r) (KmMinusE m)) := by
  have huniv : (KmMinusE m).IsUniversal ⟨2, by omega⟩ := by
    intro v hne
    unfold KmMinusE; dsimp only
    rw [bne_iff_ne.mpr (Ne.symm hne), Bool.true_and]
    have h0 : ((2 : Nat) == 0) = false := rfl
    have h1 : ((2 : Nat) == 1) = false := rfl
    simp [h0, h1]
  exact non_ensnaring_universal_in_H (by omega) (KmMinusE m) huniv r

/-- Case `m ≥ 5` and `n - m ≥ 3` odd: the complement of `K_m - e` has only the single edge `{0, 1}`,
which is a subgraph of `C_m`, so Theorem 3(b) applies immediately. -/
theorem compl_KmMinusE_odd_gap_not_ensnaring {m : Nat} (hm : 5 ≤ m) (r : Nat) :
    ¬ IsEnsnaring (SimpleGraph.complN m (m + 3 + 2 * r) (KmMinusE m)) := by
  have hsub : ComplementSubgraphCycle (KmMinusE m) := by
    refine ⟨id, id, fun _ => rfl, fun _ => rfl, ?_⟩
    intro i j hne hadj
    unfold KmMinusE at hadj; dsimp only [id] at hadj
    have hbne : (i != j) = true := bne_iff_ne.mpr hne
    rw [hbne, Bool.true_and] at hadj
    have hor : ((i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0)) = true := by
      cases h : ((i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0))
      · rw [h] at hadj; cases hadj
      · rfl
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hor
    rcases hor with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · left; rw [hi, hj, Nat.mod_eq_of_lt (by omega)]
    · right; rw [hi, hj, Nat.mod_eq_of_lt (by omega)]
  exact non_ensnaring_cycle_subgraph hm (KmMinusE m) hsub r

/-! ### Section 3: Directed Shifts, `swap01` Automorphism, and the Master `0-1` Return Theorem -/

/-- Shift position `p : Fin n` by `k` steps in direction `d` (`true` = CW `+1`, `false` = CCW `-1`). -/
def shiftDir {n : Nat} (p : Fin n) (d : Bool) : Nat → Fin n
  | 0 => p
  | k + 1 => shiftPos (shiftDir p d k) d

theorem shiftDir_zero {n : Nat} (p : Fin n) (d : Bool) : shiftDir p d 0 = p := rfl

theorem shiftDir_one {n : Nat} (p : Fin n) (d : Bool) : shiftDir p d 1 = shiftPos p d := rfl

theorem shiftDir_succ {n : Nat} (p : Fin n) (d : Bool) (k : Nat) :
    shiftDir p d (k + 1) = shiftPos (shiftDir p d k) d := rfl

theorem shiftDir_add {n : Nat} (p : Fin n) (d : Bool) (a b : Nat) :
    shiftDir (shiftDir p d a) d b = shiftDir p d (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [shiftDir_succ, ih, Nat.add_succ, ← shiftDir_succ]

theorem shiftDir_true {n : Nat} (p : Fin n) (k : Nat) :
    shiftDir p true k = shiftCW p k := by
  induction k with
  | zero => exact (shiftCW_zero p).symm
  | succ k ih => rw [shiftDir_succ, ih, ← shiftCW_succ]

theorem shiftDir_succ_left {n : Nat} (p : Fin n) (d : Bool) (k : Nat) :
    shiftDir (shiftPos p d) d k = shiftDir p d (k + 1) := by
  rw [← shiftDir_one p d, shiftDir_add, Nat.add_comm]

theorem shiftDir_inv_step {n : Nat} (p : Fin n) (d : Bool) (k : Nat) :
    shiftPos (shiftDir p d (k + 1)) (!d) = shiftDir p d k := by
  rw [shiftDir_succ, shiftPos_inv]

theorem shiftDir_n {n : Nat} (_hn : 0 < n) (p : Fin n) (d : Bool) :
    shiftDir p d n = p := by
  cases d
  · have hinv : ∀ k : Nat, shiftDir (shiftDir p false k) true k = p := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [shiftDir_succ p false k, ← shiftDir_succ_left,
          show shiftPos (shiftPos (shiftDir p false k) false) true = shiftDir p false k from
            shiftPos_inv (shiftDir p false k) false]; exact ih
    have hcw : shiftDir (shiftDir p false n) true n = shiftDir p false n := by
      rw [shiftDir_true, ← shiftCW_mod, Nat.mod_self, shiftCW_zero]
    rw [hinv n] at hcw
    exact hcw.symm
  · rw [shiftDir_true, ← shiftCW_mod, Nat.mod_self, shiftCW_zero]

theorem shiftDir_mod {n : Nat} (hn : 0 < n) (p : Fin n) (d : Bool) (k : Nat) :
    shiftDir p d (k % n) = shiftDir p d k := by
  have hmul : ∀ q : Nat, shiftDir p d (n * q) = p := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, ← shiftDir_add, ih, shiftDir_n hn]
  conv => rhs; rw [← Nat.div_add_mod k n, ← shiftDir_add, hmul (k / n)]

theorem shiftDir_pred {n : Nat} (hn : 1 ≤ n) (p : Fin n) (d : Bool) :
    shiftDir p d (n - 1) = shiftPos p (!d) := by
  have h1 : shiftPos (shiftDir p d (n - 1)) d = p := by
    rw [← shiftDir_succ, show n - 1 + 1 = n from by omega, shiftDir_n (by omega)]
  have h2 : shiftPos (shiftPos (shiftDir p d (n - 1)) d) (!d) = shiftPos p (!d) :=
    congrArg (fun q => shiftPos q (!d)) h1
  rw [shiftPos_inv] at h2
  exact h2

theorem shiftDir_inj_of_lt {n : Nat} (p : Fin n) (d : Bool) {a b : Nat}
    (ha : a < n) (hb : b < n) (heq : shiftDir p d a = shiftDir p d b) : a = b := by
  cases d
  · have hback : ∀ c : Nat, c < n → shiftDir p false c = shiftCW p (n - c) := by
      intro c hc
      have h1 : shiftDir (shiftDir p false c) true c = p := by
        induction c with
        | zero => rfl
        | succ c ih =>
          rw [shiftDir_succ p false c, ← shiftDir_succ_left,
            show shiftPos (shiftPos (shiftDir p false c) false) true = shiftDir p false c from
              shiftPos_inv (shiftDir p false c) false]; exact ih (by omega)
      have h2 : shiftCW (shiftCW p (n - c)) c = p := by
        rw [shiftCW_add, show n - c + c = n from by omega, ← shiftCW_mod, Nat.mod_self, shiftCW_zero]
      rw [shiftDir_true] at h1
      have h3 : shiftCW (shiftDir p false c) c = shiftCW (shiftCW p (n - c)) c := by rw [h1, h2]
      have hinj : ∀ x y : Fin n, shiftCW x c = shiftCW y c → x = y := by
        intro x y hxy
        have hx : shiftCW (shiftCW x c) (n - c) = shiftCW (shiftCW y c) (n - c) :=
          congrArg (fun z => shiftCW z (n - c)) hxy
        rw [shiftCW_add, shiftCW_add, show c + (n - c) = n from by omega,
            ← shiftCW_mod, Nat.mod_self, shiftCW_zero, ← shiftCW_mod, Nat.mod_self, shiftCW_zero] at hx
        exact hx
      exact hinj _ _ h3
    rw [hback a ha, hback b hb] at heq
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · exact hb0.symm
      · conv at heq => lhs; rw [Nat.sub_zero, ← shiftCW_mod, Nat.mod_self, shiftCW_zero]
        have hne := shiftCW_ne_of_lt p (by omega : 0 < n) (by omega : n - b < n) (by omega : 0 ≠ n - b)
        rw [shiftCW_zero] at hne; exact absurd heq hne
    · by_cases hb0 : b = 0
      · subst hb0
        conv at heq => rhs; rw [Nat.sub_zero, ← shiftCW_mod, Nat.mod_self, shiftCW_zero]
        have hne := shiftCW_ne_of_lt p (by omega : n - a < n) (by omega : 0 < n) (by omega : n - a ≠ 0)
        rw [shiftCW_zero] at hne; exact absurd heq hne
      · exact Classical.byContradiction fun hne =>
          shiftCW_ne_of_lt p (by omega : n - a < n) (by omega : n - b < n) (by omega) heq
  · rw [shiftDir_true, shiftDir_true] at heq
    exact Classical.byContradiction fun hne =>
      shiftCW_ne_of_lt p ha hb hne heq

theorem shiftDir_ne_of_lt {n : Nat} (p : Fin n) (d : Bool) {a b : Nat}
    (ha : a < n) (hb : b < n) (hne : a ≠ b) : shiftDir p d a ≠ shiftDir p d b :=
  fun h => hne (shiftDir_inj_of_lt p d ha hb h)

/-- Every position `q : Fin n` can be written as `shiftDir p d i` for some `i < n`. -/
theorem exists_shiftDir {n : Nat} (p q : Fin n) (d : Bool) :
    ∃ i : Nat, i < n ∧ shiftDir p d i = q := by
  have hcw_eq : ∀ a b : Fin n, shiftDir a true (cyclicDist a b) = b := by
    intro a b
    rw [shiftDir_true]
    apply Fin.ext; unfold shiftCW cyclicDist; dsimp only
    have ha := a.isLt; have hb := b.isLt
    have h1 : (a.val + (b.val + n - a.val) % n) % n = (a.val + (b.val + n - a.val)) % n :=
      Nat.add_mod_mod _ _ _
    rw [h1, show a.val + (b.val + n - a.val) = b.val + n from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  cases d
  · refine ⟨cyclicDist q p, cyclicDist_lt q p, ?_⟩
    have hinv : ∀ (a : Fin n) (k : Nat), shiftDir (shiftDir a true k) false k = a := by
      intro a k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [shiftDir_succ a true k, ← shiftDir_succ_left,
          show shiftPos (shiftPos (shiftDir a true k) true) false = shiftDir a true k from
            shiftPos_inv (shiftDir a true k) true]; exact ih
    conv => lhs; arg 1; rw [← hcw_eq q p]
    exact hinv q (cyclicDist q p)
  · exact ⟨cyclicDist p q, cyclicDist_lt p q, hcw_eq p q⟩

/-- Involution swapping vertices `0` and `1` in `Fin n` (for `n ≥ 2`). -/
def swap01 {n : Nat} (hn : 2 ≤ n) (v : Fin n) : Fin n :=
  if v.val = 0 then ⟨1, by omega⟩
  else if v.val = 1 then ⟨0, by omega⟩
  else v

theorem swap01_involution {n : Nat} (hn : 2 ≤ n) (v : Fin n) :
    swap01 hn (swap01 hn v) = v := by
  unfold swap01
  by_cases h0 : v.val = 0
  · rw [if_pos h0, if_neg (by dsimp; omega), if_pos rfl]; exact Fin.ext h0.symm
  · rw [if_neg h0]
    by_cases h1 : v.val = 1
    · rw [if_pos h1, if_pos rfl]; exact Fin.ext h1.symm
    · rw [if_neg h1, if_neg h0, if_neg h1]

theorem swap01_adj {m n : Nat} (hm : 2 ≤ m) (hmn : m ≤ n) (u v : Fin n) :
    (SimpleGraph.complN m n (KmMinusE m)).adj (swap01 (by omega) u) (swap01 (by omega) v) =
    (SimpleGraph.complN m n (KmMinusE m)).adj u v := by
  have hn : 2 ≤ n := by omega
  by_cases heq : u = v
  · subst heq; rw [SimpleGraph.loopless, SimpleGraph.loopless]
  · have hne' : swap01 hn u ≠ swap01 hn v := fun h => heq (by
      have := congrArg (swap01 hn) h; rw [swap01_involution, swap01_involution] at this; exact this)
    cases h1 : (SimpleGraph.complN m n (KmMinusE m)).adj u v
    · rw [complN_KmMinusE_adj_false u v heq] at h1
      rw [complN_KmMinusE_adj_false _ _ hne']
      unfold swap01
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0 <;>
        by_cases hu1 : u.val = 1 <;> by_cases hv1 : v.val = 1 <;>
        simp [hu0, hv0, hu1, hv1] <;> omega
    · rw [complN_KmMinusE_adj u v heq] at h1
      rw [complN_KmMinusE_adj _ _ hne']
      unfold swap01
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0 <;>
        by_cases hu1 : u.val = 1 <;> by_cases hv1 : v.val = 1 <;>
        simp [hu0, hv0, hu1, hv1] <;> omega

/-- Apply an involution `σ` to the vertex labels of a stone diagram. -/
def applyInvolution {n : Nat} (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v) (s : State n) :
    State n where
  pos p := σ (s.pos p)
  inv v := s.inv (σ v)
  left_inv p := by rw [hinv, s.left_inv]
  right_inv v := by rw [s.right_inv, hinv]
  stone := s.stone
  dir := s.dir

theorem applyInvolution_involution {n : Nat} (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v)
    (s : State n) : applyInvolution σ hinv (applyInvolution σ hinv s) = s := by
  apply State.ext
  · funext p; simp [applyInvolution, hinv]
  · rfl
  · rfl

theorem applyInvolution_conj {n : Nat} (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v)
    (s : State n) : conj (applyInvolution σ hinv s) = applyInvolution σ hinv (conj s) := by
  apply State.ext <;> rfl

theorem refractStep_applyInvolution {n : Nat} (G : SimpleGraph n)
    (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v)
    (hauto : ∀ u v, G.adj (σ u) (σ v) = G.adj u v) (s : State n) :
    refractStep G (applyInvolution σ hinv s) = applyInvolution σ hinv (refractStep G s) := by
  apply State.ext
  · funext p
    rw [refractStep_pos]
    dsimp only [applyInvolution]
    rw [refractStep_pos]
    dsimp only [State.swapAt]
    by_cases h1 : p = s.stone
    · rw [if_pos h1, if_pos h1]
    · by_cases h2 : p = shiftPos s.stone s.dir
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
  · cases hc : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir))
    · have hc' : G.adj ((applyInvolution σ hinv s).pos (applyInvolution σ hinv s).stone)
          ((applyInvolution σ hinv s).pos (shiftPos (applyInvolution σ hinv s).stone (applyInvolution σ hinv s).dir)) = false := by
        dsimp only [applyInvolution]; rw [hauto, hc]
      rw [refractStep_stone_of_false _ _ hc']
      dsimp only [applyInvolution]
      rw [refractStep_stone_of_false _ _ hc]
    · have hc' : G.adj ((applyInvolution σ hinv s).pos (applyInvolution σ hinv s).stone)
          ((applyInvolution σ hinv s).pos (shiftPos (applyInvolution σ hinv s).stone (applyInvolution σ hinv s).dir)) = true := by
        dsimp only [applyInvolution]; rw [hauto, hc]
      rw [refractStep_stone_of_true _ _ hc']
      dsimp only [applyInvolution]
      rw [refractStep_stone_of_true _ _ hc]
  · cases hc : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir))
    · have hc' : G.adj ((applyInvolution σ hinv s).pos (applyInvolution σ hinv s).stone)
          ((applyInvolution σ hinv s).pos (shiftPos (applyInvolution σ hinv s).stone (applyInvolution σ hinv s).dir)) = false := by
        dsimp only [applyInvolution]; rw [hauto, hc]
      rw [refractStep_dir_of_false _ _ hc']
      dsimp only [applyInvolution]
      rw [refractStep_dir_of_false _ _ hc]
    · have hc' : G.adj ((applyInvolution σ hinv s).pos (applyInvolution σ hinv s).stone)
          ((applyInvolution σ hinv s).pos (shiftPos (applyInvolution σ hinv s).stone (applyInvolution σ hinv s).dir)) = true := by
        dsimp only [applyInvolution]; rw [hauto, hc]
      rw [refractStep_dir_of_true _ _ hc']
      dsimp only [applyInvolution]
      rw [refractStep_dir_of_true _ _ hc]

theorem stepIter_applyInvolution {n : Nat} (G : SimpleGraph n)
    (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v)
    (hauto : ∀ u v, G.adj (σ u) (σ v) = G.adj u v) (t : Nat) (s : State n) :
    stepIter G t (applyInvolution σ hinv s) = applyInvolution σ hinv (stepIter G t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [stepIter]
    rw [refractStep_applyInvolution G σ hinv hauto, ih]

theorem replicaDelta_applyInvolution {n : Nat}
    (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v) (s : State n) (v : Fin n) :
    replicaDelta (applyInvolution σ hinv s) v = replicaDelta s (σ v) := by
  unfold replicaDelta applyInvolution; dsimp only
  have heq : ∀ a : Fin n, (v = σ a) ↔ (σ v = a) := fun a =>
    ⟨fun h => by rw [h, hinv], fun h => by rw [← h, hinv]⟩
  by_cases h1 : σ v = s.pos s.stone
  · rw [if_pos ((heq _).mpr h1), if_pos h1]
  · rw [if_neg (fun h => h1 ((heq _).mp h)), if_neg h1]
    by_cases h2 : σ v = s.pos (shiftPos s.stone s.dir)
    · rw [if_pos ((heq _).mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 ((heq _).mp h)), if_neg h2]

theorem netReplica_applyInvolution {n : Nat} (G : SimpleGraph n)
    (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v)
    (hauto : ∀ u v, G.adj (σ u) (σ v) = G.adj u v) (t : Nat) (s : State n) (v : Fin n) :
    netReplica G (applyInvolution σ hinv s) t v = netReplica G s t (σ v) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [netReplica]
    rw [replicaDelta_applyInvolution, refractStep_applyInvolution G σ hinv hauto, ih]

/-- Single-step conjugation identity for `replicaDelta`: reversing after one step negates every
replica's displacement. -/
theorem replicaDelta_conj_refractStep {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) (s : State n)
    (v : Fin n) :
    replicaDelta (conj (refractStep G s)) v = - replicaDelta s v := by
  let j := s.stone
  let k := shiftPos j s.dir
  have hjk : j ≠ k := Ne.symm (shiftPos_ne_self hn j s.dir)
  have hpos_ne : s.pos j ≠ s.pos k := fun h => hjk (s.pos_inj h)
  cases hc : G.adj (s.pos j) (s.pos k)
  · have hst : (conj (refractStep G s)).stone = k := refractStep_stone_of_false G s hc
    have hdir : (conj (refractStep G s)).dir = !s.dir := by
      simp [conj, refractStep_dir_of_false G s hc]
    have hnext : shiftPos (conj (refractStep G s)).stone (conj (refractStep G s)).dir = j := by
      rw [hst, hdir]; exact shiftPos_inv j s.dir
    have hp1 : (conj (refractStep G s)).pos (conj (refractStep G s)).stone = s.pos j := by
      rw [hst]; dsimp only [conj]; rw [refractStep_pos]; unfold State.swapAt
      rw [if_neg (Ne.symm hjk), if_pos rfl]
    have hp2 : (conj (refractStep G s)).pos
        (shiftPos (conj (refractStep G s)).stone (conj (refractStep G s)).dir) = s.pos k := by
      rw [hnext]; dsimp only [conj]; rw [refractStep_pos]; unfold State.swapAt
      rw [if_pos rfl]
    unfold replicaDelta
    rw [hp1, hp2, hdir]
    have hsign : dirSign (!s.dir) = - dirSign s.dir := by cases s.dir <;> rfl
    rw [hsign]
    by_cases hv1 : v = s.pos j
    · rw [if_pos hv1, if_pos hv1]
    · rw [if_neg hv1, if_neg hv1]
      by_cases hv2 : v = s.pos k
      · rw [if_pos hv2, if_pos hv2]
      · rw [if_neg hv2, if_neg hv2]; rfl
  · have hst : (conj (refractStep G s)).stone = j := refractStep_stone_of_true G s hc
    have hdir : (conj (refractStep G s)).dir = s.dir := by
      simp [conj, refractStep_dir_of_true G s hc]
    have hnext : shiftPos (conj (refractStep G s)).stone (conj (refractStep G s)).dir = k := by
      rw [hst, hdir]
    have hp1 : (conj (refractStep G s)).pos (conj (refractStep G s)).stone = s.pos k := by
      rw [hst]; dsimp only [conj]; rw [refractStep_pos]; unfold State.swapAt
      rw [if_pos rfl]
    have hp2 : (conj (refractStep G s)).pos
        (shiftPos (conj (refractStep G s)).stone (conj (refractStep G s)).dir) = s.pos j := by
      rw [hnext]; dsimp only [conj]; rw [refractStep_pos]; unfold State.swapAt
      rw [if_neg (Ne.symm hjk), if_pos rfl]
    unfold replicaDelta
    rw [hp1, hp2, hdir]
    by_cases hv1 : v = s.pos j
    · rw [if_pos hv1, if_neg (by rw [hv1]; exact hpos_ne), if_pos hv1]
    · rw [if_neg hv1]
      by_cases hv2 : v = s.pos k
      · rw [if_pos hv2, if_pos hv2]; omega
      · rw [if_neg hv2, if_neg hv2, if_neg hv1]; omega

/-- Multi-step conjugation identity for `stepIter` and `netReplica`. -/
theorem stepIter_conj_stepIter {n : Nat} (G : SimpleGraph n) (t : Nat) (s : State n) :
    stepIter G t (conj (stepIter G t s)) = conj s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have h1 : stepIter G (t + 1) s = stepIter G t (refractStep G s) := rfl
    rw [h1, show t + 1 = t + 1 from rfl, stepIter_add, ih (refractStep G s)]
    exact refractStep_conj_refractStep G s

theorem netReplica_conj_stepIter {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) (t : Nat)
    (s : State n) (v : Fin n) :
    netReplica G (conj (stepIter G t s)) t v = - netReplica G s t v := by
  induction t generalizing s with
  | zero => simp [netReplica]
  | succ t ih =>
    have h1 : stepIter G (t + 1) s = stepIter G t (refractStep G s) := rfl
    rw [h1, netReplica_add, ih (refractStep G s), stepIter_conj_stepIter G t (refractStep G s)]
    rw [show netReplica G (conj (refractStep G s)) 1 v = replicaDelta (conj (refractStep G s)) v from by
      simp [netReplica]]
    rw [replicaDelta_conj_refractStep hn G s v]
    simp only [netReplica]; omega

/-- A state `s` is a `0-1` swap step (in either order `0→1` or `1→0`). -/
def IsZeroOneSwap {n : Nat} (s : State n) : Prop :=
  ((s.pos s.stone).val = 0 ∧ (s.pos (shiftPos s.stone s.dir)).val = 1) ∨
  ((s.pos s.stone).val = 1 ∧ (s.pos (shiftPos s.stone s.dir)).val = 0)

/-- A state `s` has `0` at `s.stone` and `1` at `shiftPos s.stone s.dir`. -/
def IsZeroToOne {n : Nat} (s : State n) : Prop :=
  (s.pos s.stone).val = 0 ∧ (s.pos (shiftPos s.stone s.dir)).val = 1

theorem refractStep_of_isZeroOneSwap {m n : Nat} (hm : 2 ≤ m) (hmn : m ≤ n) (s : State n)
    (h01 : IsZeroOneSwap s) :
    refractStep (SimpleGraph.complN m n (KmMinusE m)) s =
      applyInvolution (swap01 (by omega)) (swap01_involution (by omega)) (conj s) := by
  have hn : 2 ≤ n := by omega
  let G := SimpleGraph.complN m n (KmMinusE m)
  let j := s.stone
  let k := shiftPos j s.dir
  have hjk : j ≠ k := Ne.symm (shiftPos_ne_self hn j s.dir)
  have hadj : G.adj (s.pos j) (s.pos k) = true := by
    rw [complN_KmMinusE_adj _ _ (fun h => hjk (s.pos_inj h))]
    exact Or.inr (Or.inr h01)
  apply State.ext
  · funext p
    rw [refractStep_pos]
    dsimp only [applyInvolution, conj, State.swapAt, swap01]
    rcases h01 with ⟨hj0, hk1⟩ | ⟨hj1, hk0⟩
    · by_cases hpj : p = j
      · subst hpj; rw [if_pos rfl, if_pos hj0]; exact Fin.ext hk1
      · rw [if_neg hpj]
        by_cases hpk : p = k
        · subst hpk; rw [if_pos rfl, if_neg (by rw [hk1]; omega), if_pos hk1]; exact Fin.ext hj0
        · rw [if_neg hpk]
          have hne0 : (s.pos p).val ≠ 0 := fun h => hpj (s.pos_inj (Fin.ext (h.trans hj0.symm)))
          have hne1 : (s.pos p).val ≠ 1 := fun h => hpk (s.pos_inj (Fin.ext (h.trans hk1.symm)))
          rw [if_neg hne0, if_neg hne1]
    · by_cases hpj : p = j
      · subst hpj; rw [if_pos rfl, if_neg (by rw [hj1]; omega), if_pos hj1]; exact Fin.ext hk0
      · rw [if_neg hpj]
        by_cases hpk : p = k
        · subst hpk; rw [if_pos rfl, if_pos hk0]; exact Fin.ext hj1
        · rw [if_neg hpk]
          have hne0 : (s.pos p).val ≠ 0 := fun h => hpk (s.pos_inj (Fin.ext (h.trans hk0.symm)))
          have hne1 : (s.pos p).val ≠ 1 := fun h => hpj (s.pos_inj (Fin.ext (h.trans hj1.symm)))
          rw [if_neg hne0, if_neg hne1]
  · exact refractStep_stone_of_true G s hadj
  · exact refractStep_dir_of_true G s hadj

/-- **Non-`01` step potential lemma**: whenever `s` is NOT a `0-1` swap step, the cyclic distance
`cyclicDist (s.inv 0) (s.inv 1)` changes by exactly `replicaDelta s 1 - replicaDelta s 0`. -/
theorem cyclicDist01_step_of_not_zeroOneSwap {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    (s : State n) (hnot : ¬ IsZeroOneSwap s) :
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    ((cyclicDist ((refractStep G s).inv v0) ((refractStep G s).inv v1) : Nat) : Int) -
    ((cyclicDist (s.inv v0) (s.inv v1) : Nat) : Int) =
    replicaDelta s v1 - replicaDelta s v0 := by
  intro v0 v1
  let j := s.stone
  let k := shiftPos j s.dir
  have hjk : j ≠ k := Ne.symm (shiftPos_ne_self (by omega) j s.dir)
  have hv01 : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
  have hinv_ne : s.inv v0 ≠ s.inv v1 := fun h => hv01 (s.inv_inj h)
  have hinv_eq := refractStep_inv_eq G s
  have hshift_r : ∀ a b : Fin n, ∀ d : Bool, a ≠ b → a ≠ shiftPos b d →
      ((cyclicDist a (shiftPos b d) : Nat) : Int) - ((cyclicDist a b : Nat) : Int) = dirSign d := by
    intro a b d hab hab'
    cases d
    · have hlt := cyclicDist_lt a b
      have hgt : 1 < cyclicDist a b := by
        apply Classical.byContradiction; intro hle
        have hpos : 0 < cyclicDist a b := by
          have h0 : cyclicDist a b ≠ 0 := fun h => hab ((cyclicDist_eq_zero_iff a b).mp h)
          omega
        have heq1 : cyclicDist a b = 1 := by omega
        apply hab'
        apply Fin.ext
        have ha := a.isLt; have hb := b.isLt
        unfold cyclicDist at heq1
        rw [shiftPos_false_val]
        by_cases hba : a.val ≤ b.val
        · have hmod : (b.val + n - a.val) % n = b.val - a.val := by
            have : b.val + n - a.val = n + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at heq1
          have : b.val + n - 1 = n + a.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt ha]
        · have hmod : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at heq1
          have : b.val + n - 1 = a.val := by omega
          rw [this, Nat.mod_eq_of_lt ha]
      have hsub := cyclicDist_shiftPos_right_false a b
      have hmod : (cyclicDist a b + n - 1) % n = cyclicDist a b - 1 := by
        have : cyclicDist a b + n - 1 = n + (cyclicDist a b - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hsub
      simp only [dirSign, Bool.false_eq_true, ↓reduceIte]; omega
    · have hlt := cyclicDist_lt a b
      have hlt' : cyclicDist a b < n - 1 := by
        apply Classical.byContradiction; intro hge
        have heq : cyclicDist a b = n - 1 := by omega
        apply hab'
        apply Fin.ext
        have ha := a.isLt; have hb := b.isLt
        unfold cyclicDist at heq
        rw [shiftPos_true_val]
        by_cases hba : a.val ≤ b.val
        · have hmod : (b.val + n - a.val) % n = b.val - a.val := by
            have : b.val + n - a.val = n + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at heq
          have : b.val + 1 = n := by omega
          rw [this, Nat.mod_self]; omega
        · have hmod : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at heq
          have : b.val + 1 = a.val := by omega
          rw [this, Nat.mod_eq_of_lt ha]
      have hadd := cyclicDist_shiftPos_right_true a b
      rw [Nat.mod_eq_of_lt (by omega)] at hadd
      simp only [dirSign, ↓reduceIte]; omega
  have hshift_l : ∀ a b : Fin n, ∀ d : Bool, a ≠ b → shiftPos a d ≠ b →
      ((cyclicDist (shiftPos a d) b : Nat) : Int) - ((cyclicDist a b : Nat) : Int) = - dirSign d := by
    intro a b d hab hab'
    cases d
    · have hlt := cyclicDist_lt a b
      have hlt' : cyclicDist a b < n - 1 := by
        apply Classical.byContradiction; intro hge
        have heq : cyclicDist a b = n - 1 := by omega
        apply hab'
        apply Fin.ext
        have ha := a.isLt; have hb := b.isLt
        unfold cyclicDist at heq
        rw [shiftPos_false_val]
        by_cases hba : a.val ≤ b.val
        · have hmod : (b.val + n - a.val) % n = b.val - a.val := by
            have : b.val + n - a.val = n + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at heq
          have : a.val = 0 := by omega
          have : b.val = n - 1 := by omega
          rw [‹a.val = 0›, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hmod : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at heq
          have : a.val + n - 1 = n + b.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
      have hadd := cyclicDist_shiftPos_left_false a b
      rw [Nat.mod_eq_of_lt (by omega)] at hadd
      simp only [dirSign, Bool.false_eq_true, ↓reduceIte]; omega
    · have hlt := cyclicDist_lt a b
      have hgt : 1 < cyclicDist a b := by
        apply Classical.byContradiction; intro hle
        have hpos : 0 < cyclicDist a b := by
          have h0 : cyclicDist a b ≠ 0 := fun h => hab ((cyclicDist_eq_zero_iff a b).mp h)
          omega
        have heq1 : cyclicDist a b = 1 := by omega
        apply hab'
        apply Fin.ext
        have ha := a.isLt; have hb := b.isLt
        unfold cyclicDist at heq1
        rw [shiftPos_true_val]
        by_cases hba : a.val ≤ b.val
        · have hmod : (b.val + n - a.val) % n = b.val - a.val := by
            have : b.val + n - a.val = n + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at heq1
          have : a.val + 1 = b.val := by omega
          rw [this, Nat.mod_eq_of_lt hb]
        · have hmod : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at heq1
          have : a.val + 1 = n := by omega
          rw [this, Nat.mod_self]; omega
      have hsub := cyclicDist_shiftPos_left_true a b
      have hmod : (cyclicDist a b + n - 1) % n = cyclicDist a b - 1 := by
        have : cyclicDist a b + n - 1 = n + (cyclicDist a b - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hsub
      simp only [dirSign, ↓reduceIte]; omega
  -- Now case-split on whether `v0` or `v1` is at `j` or `k` (they cannot BOTH be in `{j, k}`!).
  by_cases h0j : v0 = s.pos j
  · have h1j : v1 ≠ s.pos j := fun h => hv01 (h0j.trans h.symm)
    have h1k : v1 ≠ s.pos k := fun h => hnot (Or.inl ⟨congrArg Fin.val h0j.symm, congrArg Fin.val h.symm⟩)
    have hi0 : s.inv v0 = j := by rw [h0j, s.left_inv]
    have hi0' : (refractStep G s).inv v0 = k := by
      rw [hinv_eq]; unfold State.swapVal; rw [if_pos h0j, s.left_inv]
    have hi1' : (refractStep G s).inv v1 = s.inv v1 := by
      rw [hinv_eq]; unfold State.swapVal; rw [if_neg h1j, if_neg h1k]
    have hne1 : k ≠ s.inv v1 := fun h => h1k (by rw [← s.right_inv v1, ← h])
    rw [hi0', hi1', hi0]
    have hd := hshift_l j (s.inv v1) s.dir (by rw [← hi0]; exact hinv_ne) hne1
    unfold replicaDelta; dsimp only [j, k] at *
    rw [if_pos h0j, if_neg h1j, if_neg h1k]; omega
  · by_cases h0k : v0 = s.pos k
    · have h1j : v1 ≠ s.pos j := fun h => hnot (Or.inr ⟨congrArg Fin.val h.symm, congrArg Fin.val h0k.symm⟩)
      have h1k : v1 ≠ s.pos k := fun h => hv01 (h0k.trans h.symm)
      have hi0 : s.inv v0 = k := by rw [h0k, s.left_inv]
      have hi0' : (refractStep G s).inv v0 = j := by
        rw [hinv_eq]; unfold State.swapVal; rw [if_neg h0j, if_pos h0k, s.left_inv]
      have hi1' : (refractStep G s).inv v1 = s.inv v1 := by
        rw [hinv_eq]; unfold State.swapVal; rw [if_neg h1j, if_neg h1k]
      have hne1 : j ≠ s.inv v1 := fun h => h1j (by rw [← s.right_inv v1, ← h])
      have hkj : shiftPos k (!s.dir) = j := shiftPos_inv j s.dir
      rw [hi0', hi1', hi0, ← hkj]
      have hd := hshift_l k (s.inv v1) (!s.dir) (by rw [← hi0]; exact hinv_ne) (by rw [hkj]; exact hne1)
      have hsign : dirSign (!s.dir) = - dirSign s.dir := by cases s.dir <;> rfl
      rw [hsign] at hd
      unfold replicaDelta; dsimp only [j, k] at *
      rw [if_neg h0j, if_pos h0k, if_neg h1j, if_neg h1k]; omega
    · have hi0' : (refractStep G s).inv v0 = s.inv v0 := by
        rw [hinv_eq]; unfold State.swapVal; rw [if_neg h0j, if_neg h0k]
      by_cases h1j : v1 = s.pos j
      · have hi1 : s.inv v1 = j := by rw [h1j, s.left_inv]
        have hi1' : (refractStep G s).inv v1 = k := by
          rw [hinv_eq]; unfold State.swapVal; rw [if_pos h1j, s.left_inv]
        have hne0 : s.inv v0 ≠ k := fun h => h0k (by rw [← s.right_inv v0, h])
        rw [hi0', hi1', hi1]
        have hd := hshift_r (s.inv v0) j s.dir (by rw [← hi1]; exact hinv_ne) hne0
        unfold replicaDelta; dsimp only [j, k] at *
        rw [if_neg h0j, if_neg h0k, if_pos h1j]; omega
      · by_cases h1k : v1 = s.pos k
        · have hi1 : s.inv v1 = k := by rw [h1k, s.left_inv]
          have hi1' : (refractStep G s).inv v1 = j := by
            rw [hinv_eq]; unfold State.swapVal; rw [if_neg h1j, if_pos h1k, s.left_inv]
          have hne0 : s.inv v0 ≠ j := fun h => h0j (by rw [← s.right_inv v0, h])
          have hkj : shiftPos k (!s.dir) = j := shiftPos_inv j s.dir
          rw [hi0', hi1', hi1, ← hkj]
          have hd := hshift_r (s.inv v0) k (!s.dir) (by rw [← hi1]; exact hinv_ne) (by rw [hkj]; exact hne0)
          have hsign : dirSign (!s.dir) = - dirSign s.dir := by cases s.dir <;> rfl
          rw [hsign] at hd
          unfold replicaDelta; dsimp only [j, k] at *
          rw [if_neg h0j, if_neg h0k, if_neg h1j, if_pos h1k]; omega
        · have hi1' : (refractStep G s).inv v1 = s.inv v1 := by
            rw [hinv_eq]; unfold State.swapVal; rw [if_neg h1j, if_neg h1k]
          rw [hi0', hi1']
          unfold replicaDelta; dsimp only [j, k] at *
          rw [if_neg h0j, if_neg h0k, if_neg h1j, if_neg h1k]; omega

/-- Telescoping version of `cyclicDist01_step_of_not_zeroOneSwap` over `t` non-`01` steps. -/
theorem cyclicDist01_iter_of_not_zeroOneSwap {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n)
    (s : State n) (t : Nat) (hnot : ∀ i < t, ¬ IsZeroOneSwap (stepIter G i s)) :
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    ((cyclicDist ((stepIter G t s).inv v0) ((stepIter G t s).inv v1) : Nat) : Int) -
    ((cyclicDist (s.inv v0) (s.inv v1) : Nat) : Int) =
    netReplica G s t v1 - netReplica G s t v0 := by
  intro v0 v1
  induction t generalizing s with
  | zero => simp [stepIter, netReplica]
  | succ t ih =>
    have hstep := cyclicDist01_step_of_not_zeroOneSwap hn G s (hnot 0 (by omega))
    have hrest := ih (refractStep G s) (fun i hi => hnot (i + 1) (by omega))
    dsimp only [v0, v1] at hstep hrest ⊢
    simp only [stepIter, netReplica]
    omega

/-- **Master `0-1` Return Theorem**:
In `G = compl_n(K_m - e)` (`m ≥ 3, n ≥ m`), if `s0` satisfies `IsZeroToOne s0` and `H ≥ 1` is the
first subsequent `0-1` swap, with `s_H = stepIter G H s0` satisfying `IsZeroToOne s_H` and
`s_H.dir = !s0.dir`, then:
1. `stepIter G (2 * H) s0 = s0`,
2. `IsMinPeriod G s0 (2 * H)`, and
3. `IsContractible G s0` (every replica has zero net displacement). -/
theorem zero_one_return_theorem {m n : Nat} (hm : 3 ≤ m) (hmn : m ≤ n)
    (s0 : State n) (H : Nat) (hH : 1 ≤ H)
    (h0 : IsZeroToOne s0)
    (hmid : ∀ i, 1 ≤ i → i < H → ¬ IsZeroOneSwap (stepIter (SimpleGraph.complN m n (KmMinusE m)) i s0))
    (hH_01 : IsZeroToOne (stepIter (SimpleGraph.complN m n (KmMinusE m)) H s0))
    (hH_dir : (stepIter (SimpleGraph.complN m n (KmMinusE m)) H s0).dir = !s0.dir) :
    let G := SimpleGraph.complN m n (KmMinusE m)
    stepIter G (2 * H) s0 = s0 ∧ IsMinPeriod G s0 (2 * H) ∧ IsContractible G s0 := by
  intro G
  have hn : 3 ≤ n := by omega
  let σ := swap01 (by omega : 2 ≤ n)
  have hσ_inv : ∀ v, σ (σ v) = v := swap01_involution (by omega)
  have hσ_auto : ∀ u v, G.adj (σ u) (σ v) = G.adj u v := swap01_adj (by omega) hmn
  let s1 := refractStep G s0
  let sH := stepIter G H s0
  have hs1_eq : s1 = applyInvolution σ hσ_inv (conj s0) :=
    refractStep_of_isZeroOneSwap (by omega) hmn s0 (Or.inl h0)
  have hsH_eq : sH = stepIter G (H - 1) s1 := by
    dsimp only [sH, s1]
    have hH' : H = 1 + (H - 1) := by omega
    conv => lhs; rw [hH', stepIter_add]
    rfl
  have hsH_app : sH = applyInvolution σ hσ_inv (stepIter G (H - 1) (conj s0)) := by
    rw [hsH_eq, hs1_eq, stepIter_applyInvolution G σ hσ_inv hσ_auto]
  have hsH1_eq : refractStep G sH = conj (stepIter G (H - 1) (conj s0)) := by
    rw [refractStep_of_isZeroOneSwap (by omega) hmn sH (Or.inl hH_01), hsH_app,
        applyInvolution_conj, applyInvolution_involution]
  -- 1. Period `2 * H`:
  have hper : stepIter G (2 * H) s0 = s0 := by
    have hsplit : 2 * H = H + (1 + (H - 1)) := by omega
    rw [hsplit, stepIter_add, stepIter_add]
    change stepIter G (H - 1) (refractStep G sH) = s0
    rw [hsH1_eq, stepIter_conj_stepIter G (H - 1) (conj s0), conj_conj]
  -- 2. Minimal period `2 * H`:
  have hmin : IsMinPeriod G s0 (2 * H) := by
    refine ⟨⟨by omega, hper⟩, ?_⟩
    intro Q hQpos hQlt hQ
    by_cases h1 : Q < H
    · have hnot := hmid Q (by omega) h1
      rw [hQ] at hnot
      exact hnot (Or.inl h0)
    · by_cases h2 : Q = H
      · rw [h2] at hQ
        have hd : (stepIter G H s0).dir = s0.dir := congrArg State.dir hQ
        rw [hH_dir] at hd
        cases hc : s0.dir <;> rw [hc] at hd <;> cases hd
      · have hQ' : 1 ≤ 2 * H - Q ∧ 2 * H - Q < H := by omega
        have hper' : stepIter G (2 * H - Q) s0 = s0 := by
          calc stepIter G (2 * H - Q) s0
              = stepIter G (2 * H - Q) (stepIter G Q s0) := by rw [hQ]
            _ = stepIter G (Q + (2 * H - Q)) s0 := (stepIter_add G Q (2 * H - Q) s0).symm
            _ = stepIter G (2 * H) s0 := by rw [show Q + (2 * H - Q) = 2 * H from by omega]
            _ = s0 := hper
        have hnot := hmid (2 * H - Q) hQ'.1 hQ'.2
        rw [hper'] at hnot
        exact hnot (Or.inl h0)
  -- 3. Contractibility (`netReplica G s0 (2 * H) v = 0` for all `v`):
  have hnet_zero : ∀ v : Fin n, netReplica G s0 (2 * H) v = 0 := by
    -- First compute `netReplica G s1 (H - 1) v1 - netReplica G s1 (H - 1) v0 = 0` via `cyclicDist01`!
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have htele := cyclicDist01_iter_of_not_zeroOneSwap hn G s1 (H - 1) (fun i hi => by
      have hEq : stepIter G i s1 = stepIter G (i + 1) s0 := by
        dsimp only [s1]; rw [Nat.add_comm, stepIter_add]; rfl
      rw [hEq]; exact hmid (i + 1) (by omega) (by omega))
    dsimp only at htele
    rw [← hsH_eq] at htele
    -- Compute `cyclicDist (s1.inv v0) (s1.inv v1)` and `cyclicDist (sH.inv v0) (sH.inv v1)`:
    have hs1_v0 : s1.inv v0 = shiftPos s0.stone s0.dir := by
      have h0eq : s0.pos s0.stone = v0 := Fin.ext h0.1
      rw [show s1 = refractStep G s0 from rfl, refractStep_inv_eq]
      unfold State.swapVal; rw [if_pos h0eq.symm, s0.left_inv]
    have hs1_v1 : s1.inv v1 = s0.stone := by
      have h0eq : s0.pos s0.stone = v0 := Fin.ext h0.1
      have h1eq : s0.pos (shiftPos s0.stone s0.dir) = v1 := Fin.ext h0.2
      have hne : v1 ≠ s0.pos s0.stone := by rw [h0eq]; intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
      rw [show s1 = refractStep G s0 from rfl, refractStep_inv_eq]
      unfold State.swapVal; rw [if_neg hne, if_pos h1eq.symm, s0.left_inv]
    have hsH_v0 : sH.inv v0 = sH.stone := by
      have h0eq : sH.pos sH.stone = v0 := Fin.ext hH_01.1
      rw [← h0eq, sH.left_inv]
    have hsH_v1 : sH.inv v1 = shiftPos sH.stone (!s0.dir) := by
      have h1eq : sH.pos (shiftPos sH.stone sH.dir) = v1 := Fin.ext hH_01.2
      rw [← hH_dir, ← h1eq, sH.left_inv]
    have hdist_eq : cyclicDist (sH.inv v0) (sH.inv v1) = cyclicDist (s1.inv v0) (s1.inv v1) := by
      rw [hsH_v0, hsH_v1, hs1_v0, hs1_v1]
      have hcd_next : ∀ p : Fin n, ∀ d : Bool,
          cyclicDist p (shiftPos p d) = if d then 1 else n - 1 := by
        intro p d
        have hpp : cyclicDist p p = 0 := (cyclicDist_eq_zero_iff p p).mpr rfl
        cases d
        · rw [cyclicDist_shiftPos_right_false, hpp, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; rfl
        · rw [cyclicDist_shiftPos_right_true, hpp, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; rfl
      have hcd_prev : ∀ p : Fin n, ∀ d : Bool,
          cyclicDist (shiftPos p d) p = if d then n - 1 else 1 := by
        intro p d
        have hinv : p = shiftPos (shiftPos p d) (!d) := (shiftPos_inv p d).symm
        conv => lhs; arg 2; rw [hinv]
        rw [hcd_next]; cases d <;> rfl
      rw [hcd_next, hcd_prev]; cases s0.dir <;> rfl
    have hdiff01 : netReplica G s1 (H - 1) v1 = netReplica G s1 (H - 1) v0 := by
      dsimp only [v0, v1] at hdist_eq htele ⊢
      rw [hdist_eq] at htele; omega
    -- Now decompose `netReplica G s0 (2 * H) v` into 4 pieces: `0→1`, `1→H`, `H→H+1`, `H+1→2H`!
    intro v
    have hsplit : 2 * H = 1 + (H - 1) + (1 + (H - 1)) := by omega
    rw [hsplit, netReplica_add, netReplica_add, netReplica_add]
    have hstep1 : stepIter G 1 s0 = s1 := rfl
    have hstepH : stepIter G (1 + (H - 1)) s0 = sH := by
      rw [stepIter_add, hstep1, ← hsH_eq]
    rw [hstep1, hstepH]
    have hstepH1 : stepIter G 1 sH = conj (stepIter G (H - 1) (conj s0)) := hsH1_eq
    rw [hstepH1, netReplica_conj_stepIter (by omega) G (H - 1) (conj s0) v]
    have hmid_eq : netReplica G s1 (H - 1) v = netReplica G (conj s0) (H - 1) (σ v) := by
      rw [hs1_eq, netReplica_applyInvolution G σ hσ_inv hσ_auto]
    -- Compute `netReplica G s0 1 v + netReplica G sH 1 v = 0`:
    have hd_sum : netReplica G s0 1 v + netReplica G sH 1 v = 0 := by
      simp only [netReplica, Int.add_zero]
      unfold replicaDelta
      have h0s0 : s0.pos s0.stone = v0 := Fin.ext h0.1
      have h1s0 : s0.pos (shiftPos s0.stone s0.dir) = v1 := Fin.ext h0.2
      have h0sH : sH.pos sH.stone = v0 := Fin.ext hH_01.1
      have h1sH : sH.pos (shiftPos sH.stone sH.dir) = v1 := Fin.ext hH_01.2
      rw [h0s0, h1s0, h0sH, h1sH, hH_dir]
      have hsign : dirSign (!s0.dir) = - dirSign s0.dir := by cases s0.dir <;> rfl
      rw [hsign]
      by_cases hv0 : v = v0
      · rw [if_pos hv0, if_pos hv0]; omega
      · rw [if_neg hv0, if_neg hv0]
        by_cases hv1 : v = v1
        · rw [if_pos hv1, if_pos hv1]; omega
        · rw [if_neg hv1, if_neg hv1]; omega
    -- Finally, `netReplica G s1 (H - 1) v - netReplica G (conj s0) (H - 1) v = 0`:
    have hcancel : netReplica G s1 (H - 1) v = netReplica G (conj s0) (H - 1) v := by
      by_cases hv0 : v = v0
      · subst hv0
        have hσ0 : σ v0 = v1 := by apply Fin.ext; simp [σ, swap01, v0, v1]
        have hσ1 : σ v1 = v0 := by apply Fin.ext; simp [σ, swap01, v0, v1]
        have heq1 : netReplica G s1 (H - 1) v1 = netReplica G (conj s0) (H - 1) v0 := by
          rw [hs1_eq, netReplica_applyInvolution G σ hσ_inv hσ_auto, hσ1]
        rw [← hdiff01, heq1]
      · by_cases hv1 : v = v1
        · subst hv1
          have hσ0 : σ v0 = v1 := by apply Fin.ext; simp [σ, swap01, v0, v1]
          have heq0 : netReplica G s1 (H - 1) v0 = netReplica G (conj s0) (H - 1) v1 := by
            rw [hs1_eq, netReplica_applyInvolution G σ hσ_inv hσ_auto, hσ0]
          rw [hdiff01, heq0]
        · have hσv : σ v = v := by
            unfold σ swap01
            have hne0 : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
            have hne1 : v.val ≠ 1 := fun h => hv1 (Fin.ext h)
            rw [if_neg hne0, if_neg hne1]
          rw [hmid_eq, hσv]
    omega
  refine ⟨hper, hmin, ?_⟩
  rw [isContractible_iff_of_period (by omega) G ⟨by omega, hper⟩]
  exact hnet_zero

/-! ### Section 4: Directed Window Chain & Universal-Gap Flip Macro-Step -/

/-- `k` consecutive non-adjacent (window) steps in direction `d` (`true` or `false`). -/
theorem window_chain_dir {n : Nat} (_hn : 3 ≤ n) (G : SimpleGraph n)
    (s : State n) (d : Bool) (hdir : s.dir = d) (k : Nat) (hk : k < n)
    (hnonadj : ∀ i, 1 ≤ i → i ≤ k → G.adj (s.pos s.stone) (s.pos (shiftDir s.stone d i)) = false) :
    let j := s.stone
    (stepIter G k s).stone = shiftDir j d k ∧
    (stepIter G k s).dir = d ∧
    (stepIter G k s).pos (shiftDir j d k) = s.pos j ∧
    (∀ i, i < k → (stepIter G k s).pos (shiftDir j d i) = s.pos (shiftDir j d (i + 1))) ∧
    (∀ i, k < i → i < n → (stepIter G k s).pos (shiftDir j d i) = s.pos (shiftDir j d i)) ∧
    (∀ i, i < k →
      (stepIter G i s).pos (stepIter G i s).stone = s.pos j ∧
      (stepIter G i s).pos (shiftPos (stepIter G i s).stone (stepIter G i s).dir) =
        s.pos (shiftDir j d (i + 1))) := by
  induction k with
  | zero =>
    refine ⟨rfl, hdir, rfl, fun _ hi => absurd hi (by omega), fun _ _ _ => rfl,
      fun _ hi => absurd hi (by omega)⟩
  | succ k ih =>
    have hih := ih (by omega) (fun i h1 h2 => hnonadj i h1 (by omega))
    rcases hih with ⟨hst, hdk, hpk, hlt, hgt, hmid⟩
    let sk := stepIter G k s
    have hsk_next : shiftPos sk.stone sk.dir = shiftDir s.stone d (k + 1) := by
      rw [hst, hdk, shiftDir_succ]
    have hsk_p1 : sk.pos (shiftPos sk.stone sk.dir) = s.pos (shiftDir s.stone d (k + 1)) := by
      rw [hsk_next]; exact hgt (k + 1) (by omega) (by omega)
    have hadj : G.adj (sk.pos sk.stone) (sk.pos (shiftPos sk.stone sk.dir)) = false := by
      rw [hsk_p1, hst, hpk]; exact hnonadj (k + 1) (by omega) (by omega)
    have hstep_eq : stepIter G (k + 1) s = refractStep G sk := by
      rw [stepIter_add]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep_eq, refractStep_stone_of_false G sk hadj, hsk_next]
    · rw [hstep_eq, refractStep_dir_of_false G sk hadj, hdk]
    · rw [hstep_eq, refractStep_pos]
      change State.swapAt sk.pos sk.stone (shiftPos sk.stone sk.dir) (shiftDir s.stone d (k + 1)) = s.pos s.stone
      rw [hsk_next, hst]
      unfold State.swapAt
      rw [if_neg (shiftDir_ne_of_lt s.stone d (by omega) (by omega) (by omega)), if_pos rfl, hpk]
    · intro i hi
      rw [hstep_eq, refractStep_pos]
      change State.swapAt sk.pos sk.stone (shiftPos sk.stone sk.dir) (shiftDir s.stone d i) = s.pos (shiftDir s.stone d (i + 1))
      rw [hsk_next, hst]
      unfold State.swapAt
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, ← hsk_next, hsk_p1, hsk_next]
      · rw [if_neg (shiftDir_ne_of_lt s.stone d (by omega) (by omega) hik),
            if_neg (shiftDir_ne_of_lt s.stone d (by omega) (by omega) (by omega))]
        exact hlt i (by omega)
    · intro i hik hin
      rw [hstep_eq, refractStep_pos]
      change State.swapAt sk.pos sk.stone (shiftPos sk.stone sk.dir) (shiftDir s.stone d i) = s.pos (shiftDir s.stone d i)
      rw [hsk_next, hst]
      unfold State.swapAt
      rw [if_neg (shiftDir_ne_of_lt s.stone d (by omega) (by omega) (by omega)),
          if_neg (shiftDir_ne_of_lt s.stone d (by omega) (by omega) (by omega))]
      exact hgt i (by omega) hin
    · intro i hi
      by_cases hik : i = k
      · subst hik; exact ⟨by rw [hst, hpk], hsk_p1⟩
      · exact hmid i (by omega)

/-- **Universal-Gap Flip Lemma**: in `G = compl_n(K_m - e)`, if `u = s.pos j` and
`v = s.pos (shiftDir j d 1)` are non-adjacent (`u, v < m`, `{u, v} ≠ {0, 1}`), and the next `g`
positions `shiftDir j d 2 .. shiftDir j d (g + 1)` are all universal (`≥ m`), then in `3 * g` steps:
- NO step `t < 3 * g` is a `0-1` swap;
- the stone lands at `shiftDir j d g` with `dir = d`;
- the `g` universal vertices shift into `shiftDir j d 0 .. shiftDir j d (g - 1)`;
- `(shiftDir j d g, shiftDir j d (g + 1))` hold `(u, v)` if `g` is even, or `(v, u)` if `g` is odd;
- all positions `shiftDir j d i` for `g + 2 ≤ i < n` are unchanged. -/
theorem flip_gap_steps {m n : Nat} (hm : 3 ≤ m) (hmn : m ≤ n)
    (s : State n) (d : Bool) (hdir : s.dir = d) (g : Nat) (hg : g + 2 ≤ n)
    (hnonadj : (SimpleGraph.complN m n (KmMinusE m)).adj (s.pos s.stone) (s.pos (shiftDir s.stone d 1)) = false)
    (huniv : ∀ i, 2 ≤ i → i ≤ g + 1 → m ≤ (s.pos (shiftDir s.stone d i)).val) :
    let G := SimpleGraph.complN m n (KmMinusE m)
    let j := s.stone
    let u := s.pos j
    let v := s.pos (shiftDir j d 1)
    (stepIter G (3 * g) s).stone = shiftDir j d g ∧
    (stepIter G (3 * g) s).dir = d ∧
    (stepIter G (3 * g) s).pos (shiftDir j d g) = (if g % 2 = 0 then u else v) ∧
    (stepIter G (3 * g) s).pos (shiftDir j d (g + 1)) = (if g % 2 = 0 then v else u) ∧
    (∀ i, i < g → m ≤ ((stepIter G (3 * g) s).pos (shiftDir j d i)).val) ∧
    (∀ i, g + 2 ≤ i → i < n → (stepIter G (3 * g) s).pos (shiftDir j d i) = s.pos (shiftDir j d i)) ∧
    (∀ t, t < 3 * g → ¬ IsZeroOneSwap (stepIter G t s)) := by
  intro G
  induction g generalizing s with
  | zero =>
    refine ⟨rfl, hdir, rfl, rfl, fun _ hi => absurd hi (by omega), fun _ _ _ => rfl,
      fun _ hi => absurd hi (by omega)⟩
  | succ g ih =>
    let j := s.stone
    let p1 := shiftPos j d
    let p2 := shiftPos p1 d
    let u := s.pos j
    let v := s.pos p1
    let x := s.pos p2
    have hn : 3 ≤ n := by omega
    have hne_uv : u ≠ v := fun h =>
      shiftPos_ne_self (by omega) j d (s.pos_inj h.symm)
    have hne_ux : u ≠ x := fun h =>
      shiftPos_twice_ne_self hn j d (s.pos_inj h.symm)
    have hne_vx : v ≠ x := fun h =>
      shiftPos_ne_self (by omega) p1 d (s.pos_inj h.symm)
    have hx_ge : m ≤ x.val := huniv 2 (by omega) (by omega)
    have hux : G.adj u x = true := by
      rw [complN_KmMinusE_adj u x hne_ux]; exact Or.inr (Or.inl hx_ge)
    have hvx : G.adj v x = true := by
      rw [complN_KmMinusE_adj v x hne_vx]; exact Or.inr (Or.inl hx_ge)
    have hflip := flip_three_steps hn G s (by rw [hdir]; exact hnonadj)
      (by rw [hdir]; exact hux) (by rw [hdir]; exact hvx)
    -- Check that none of the 3 flip steps (`t = 0, 1, 2`) is a `0-1` swap!
    have hnot0 : ¬ IsZeroOneSwap s := by
      intro h01
      have htrue : G.adj u v = true := by
        rw [complN_KmMinusE_adj u v hne_uv]
        exact Or.inr (Or.inr (by unfold IsZeroOneSwap at h01; rw [hdir] at h01; exact h01))
      rw [show G.adj u v = false from hnonadj] at htrue; cases htrue
    have hnot1 : ¬ IsZeroOneSwap (stepIter G 1 s) := by
      have hst1 : (stepIter G 1 s).stone = p1 := by
        change (refractStep G s).stone = p1; rw [refractStep_stone_of_false G s (by rw [hdir]; exact hnonadj), hdir]
      have hdir1 : (stepIter G 1 s).dir = d := by
        change (refractStep G s).dir = d; rw [refractStep_dir_of_false G s (by rw [hdir]; exact hnonadj), hdir]
      have hp2_1 : (stepIter G 1 s).pos (shiftPos (stepIter G 1 s).stone (stepIter G 1 s).dir) = x := by
        rw [hst1, hdir1]; change (refractStep G s).pos p2 = x
        rw [refractStep_pos]; unfold State.swapAt; rw [hdir]
        rw [if_neg (shiftPos_twice_ne_self hn j d), if_neg (shiftPos_ne_self (by omega) p1 d)]
      intro h01; unfold IsZeroOneSwap at h01; rw [hp2_1] at h01; rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hnot2 : ¬ IsZeroOneSwap (stepIter G 2 s) := by
      let s1 := refractStep G s
      have hst1 : s1.stone = p1 := by rw [refractStep_stone_of_false G s (by rw [hdir]; exact hnonadj), hdir]
      have hdir1 : s1.dir = d := by rw [refractStep_dir_of_false G s (by rw [hdir]; exact hnonadj), hdir]
      have hp1_1 : s1.pos p1 = u := by
        rw [refractStep_pos]; unfold State.swapAt; rw [hdir]
        rw [if_neg (shiftPos_ne_self (by omega) j d), if_pos rfl]
      have hp2_1 : s1.pos p2 = x := by
        rw [refractStep_pos]; unfold State.swapAt; rw [hdir]
        rw [if_neg (shiftPos_twice_ne_self hn j d), if_neg (shiftPos_ne_self (by omega) p1 d)]
      have hadj1 : G.adj (s1.pos s1.stone) (s1.pos (shiftPos s1.stone s1.dir)) = true := by
        rw [hst1, hdir1, hp1_1, hp2_1]; exact hux
      have hst2 : (stepIter G 2 s).stone = p1 := by
        change (refractStep G s1).stone = p1; rw [refractStep_stone_of_true G s1 hadj1, hst1]
      have hp1_2 : (stepIter G 2 s).pos (stepIter G 2 s).stone = x := by
        rw [hst2]; change (refractStep G s1).pos p1 = x
        rw [refractStep_pos]; unfold State.swapAt; rw [hst1, hdir1, if_pos rfl, hp2_1]
      intro h01; unfold IsZeroOneSwap at h01; rw [hp1_2] at h01; rcases h01 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    -- Apply IH to `s3 = stepIter G 3 s`:
    rcases (⟨stepIter G 3 s, rfl⟩ : ∃ s3, s3 = stepIter G 3 s) with ⟨s3, hs3_def⟩
    have hs3_st : s3.stone = p1 := by rw [hs3_def]; exact hflip.1.trans (by rw [hdir])
    have hs3_dir : s3.dir = d := by rw [hs3_def]; exact hflip.2.1.trans hdir
    have hs3_j : s3.pos j = x := by rw [hs3_def]; have h := hflip.2.2.1; rw [hdir] at h; exact h
    have hs3_p1 : s3.pos p1 = v := by rw [hs3_def]; have h := hflip.2.2.2.1; rw [hdir] at h; exact h
    have hs3_p2 : s3.pos p2 = u := by rw [hs3_def]; have h := hflip.2.2.2.2.1; rw [hdir] at h; exact h
    have hs3_other : ∀ i, 3 ≤ i → i < n → s3.pos (shiftDir j d i) = s.pos (shiftDir j d i) := by
      intro i hi3 hin
      rw [hs3_def]
      exact hflip.2.2.2.2.2.1 (shiftDir j d i)
        (shiftDir_ne_of_lt j d hin (by omega : 0 < n) (by omega))
        (by rw [hdir]; exact shiftDir_ne_of_lt j d hin (by omega : 1 < n) (by omega))
        (by rw [hdir]; exact shiftDir_ne_of_lt j d hin (by omega : 2 < n) (by omega))
    have hih := ih s3 hs3_dir (by omega)
      (by rw [hs3_st, hs3_p1, shiftDir_one, hs3_p2, G.symm]; exact hnonadj)
      (fun i hi2 hig => by
        rw [hs3_st]; change m ≤ (s3.pos (shiftDir (shiftPos j d) d i)).val
        rw [shiftDir_succ_left, hs3_other (i + 1) (by omega) (by omega)]
        exact huniv (i + 1) (by omega) (by omega))
    rcases hih with ⟨hst', hdir', hp_g, hp_g1, huniv', hother', hnot'⟩
    have h3g : stepIter G (3 * (g + 1)) s = stepIter G (3 * g) s3 := by
      rw [show 3 * (g + 1) = 3 + 3 * g from by omega, stepIter_add, ← hs3_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h3g, hst', hs3_st]; exact shiftDir_succ_left j d g
    · rw [h3g, hdir']
    · rw [h3g, ← shiftDir_succ_left]
      change (stepIter G (3 * g) s3).pos (shiftDir p1 d g) = _
      rw [← hs3_st, hp_g, hs3_st, hs3_p1, shiftDir_one, hs3_p2]
      by_cases hev : g % 2 = 0
      · rw [if_pos hev, if_neg (by omega)]; rfl
      · rw [if_neg hev, if_pos (by omega)]
    · rw [h3g, show g + 1 + 1 = (g + 1) + 1 from rfl, ← shiftDir_succ_left]
      change (stepIter G (3 * g) s3).pos (shiftDir p1 d (g + 1)) = _
      rw [← hs3_st, hp_g1, hs3_st, hs3_p1, shiftDir_one, hs3_p2]
      by_cases hev : g % 2 = 0
      · rw [if_pos hev, if_neg (by omega)]
      · rw [if_neg hev, if_pos (by omega)]; rfl
    · intro i hi
      rw [h3g]
      cases i with
      | zero =>
        rw [shiftDir_zero]
        have h1 : j = shiftDir s3.stone d (n - 1) := by
          rw [hs3_st]; change j = shiftDir (shiftPos j d) d (n - 1)
          rw [shiftDir_succ_left, show n - 1 + 1 = n from by omega, shiftDir_n (by omega)]
        change m ≤ ((stepIter G (3 * g) s3).pos j).val
        rw [h1, hother' (n - 1) (by omega) (by omega), ← h1, hs3_j]
        exact hx_ge
      | succ i =>
        rw [← shiftDir_succ_left]
        change m ≤ ((stepIter G (3 * g) s3).pos (shiftDir p1 d i)).val
        rw [← hs3_st]
        exact huniv' i (by omega)
    · intro i hi hin
      rw [h3g]
      have hi1 : i = (i - 1) + 1 := by omega
      rw [hi1, ← shiftDir_succ_left]
      change (stepIter G (3 * g) s3).pos (shiftDir p1 d (i - 1)) = s.pos (shiftDir p1 d (i - 1))
      rw [← hs3_st, hother' (i - 1) (by omega) (by omega), hs3_st]
      change s3.pos (shiftDir (shiftPos j d) d (i - 1)) = s.pos (shiftDir (shiftPos j d) d (i - 1))
      rw [shiftDir_succ_left, ← hi1, hs3_other i (by omega) hin]
    · intro t ht
      by_cases ht3 : t < 3
      · match t, ht3 with
        | 0, _ => exact hnot0
        | 1, _ => exact hnot1
        | 2, _ => exact hnot2
      · have hEq : stepIter G t s = stepIter G (t - 3) s3 := by
          rw [hs3_def, ← stepIter_add, show 3 + (t - 3) = t from by omega]
        rw [hEq]; exact hnot' (t - 3) (by omega)

/-! ### Section 5: Complete Analysis of `compl_{m+1}(K_m - e)` (`m ≥ 3`) & Exact Orbit Spectrum -/

theorem isContractible_applyInvolution {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v)
    (hauto : ∀ u v, G.adj (σ u) (σ v) = G.adj u v) (s : State n) :
    IsContractible G (applyInvolution σ hinv s) ↔ IsContractible G s := by
  rcases exists_period G s with ⟨P, hPpos, hP⟩
  have hP' : IsPeriod G (applyInvolution σ hinv s) P :=
    ⟨hPpos, by rw [stepIter_applyInvolution G σ hinv hauto, hP]⟩
  rw [isContractible_iff_of_period hn G hP', isContractible_iff_of_period hn G ⟨hPpos, hP⟩]
  constructor
  · intro h v
    have hv := h (σ v)
    rw [netReplica_applyInvolution G σ hinv hauto, hinv] at hv
    exact hv
  · intro h v
    rw [netReplica_applyInvolution G σ hinv hauto]
    exact h (σ v)

theorem isMinPeriod_applyInvolution {n : Nat} (G : SimpleGraph n)
    (σ : Fin n → Fin n) (hinv : ∀ v, σ (σ v) = v)
    (hauto : ∀ u v, G.adj (σ u) (σ v) = G.adj u v) (s : State n) (P : Nat) :
    IsMinPeriod G (applyInvolution σ hinv s) P ↔ IsMinPeriod G s P := by
  have hiff : ∀ Q, stepIter G Q (applyInvolution σ hinv s) = applyInvolution σ hinv s ↔
      stepIter G Q s = s := by
    intro Q
    rw [stepIter_applyInvolution G σ hinv hauto]
    constructor
    · intro h
      have h2 := congrArg (applyInvolution σ hinv) h
      rw [applyInvolution_involution, applyInvolution_involution] at h2
      exact h2
    · intro h; rw [h]
  unfold IsMinPeriod IsPeriod
  constructor
  · rintro ⟨⟨hPpos, hP⟩, hmin⟩
    exact ⟨⟨hPpos, (hiff P).mp hP⟩, fun Q hQ1 hQ2 hQ => hmin Q hQ1 hQ2 ((hiff Q).mpr hQ)⟩
  · rintro ⟨⟨hPpos, hP⟩, hmin⟩
    exact ⟨⟨hPpos, (hiff P).mpr hP⟩, fun Q hQ1 hQ2 hQ => hmin Q hQ1 hQ2 ((hiff Q).mp hQ)⟩

/-- One full revolution of `m + 1` steps in `compl_{m+1}(K_m - e)`:
when `x = m` sits immediately behind the stone (`shiftDir j d m`) and the carrier `s.pos j` is
not in `{0, 1, m}`, the carrier crosses `m - 2` non-universal vertices and flips across `x` in
`(m - 2) + 3 = m + 1` steps with NO `0-1` swaps, cyclically shifting the `m` non-universal vertices
by `+1` relative to the new stone position. -/
theorem one_revolution_m_plus_1 {m : Nat} (hm : 3 ≤ m) (s : State (m + 1)) (d : Bool)
    (hdir : s.dir = d)
    (hx : (s.pos (shiftDir s.stone d m)).val = m)
    (hcar0 : (s.pos s.stone).val ≠ 0)
    (hcar1 : (s.pos s.stone).val ≠ 1) :
    let G := SimpleGraph.complN m (m + 1) (KmMinusE m)
    let j := s.stone
    (stepIter G (m + 1) s).stone = shiftDir j d (m - 1) ∧
    (stepIter G (m + 1) s).dir = d ∧
    ((stepIter G (m + 1) s).pos (shiftDir (stepIter G (m + 1) s).stone d m)).val = m ∧
    (∀ i, i < m →
      (stepIter G (m + 1) s).pos (shiftDir (stepIter G (m + 1) s).stone d ((i + 1) % m)) =
        s.pos (shiftDir j d i)) ∧
    (∀ t, t < m + 1 → ¬ IsZeroOneSwap (stepIter G t s)) := by
  intro G j
  have hcar_lt : (s.pos j).val < m := by
    have hne : j ≠ shiftDir j d m := shiftDir_ne_of_lt j d (by omega : 0 < m + 1) (by omega) (by omega)
    have hpne : s.pos j ≠ s.pos (shiftDir j d m) := fun h => hne (s.pos_inj h)
    have hlt := (s.pos j).isLt
    have hval : (s.pos j).val ≠ m := fun h => hpne (Fin.ext (h.trans hx.symm))
    omega
  have hlt_m : ∀ i, i < m → (s.pos (shiftDir j d i)).val < m := by
    intro i hi
    have hne : shiftDir j d i ≠ shiftDir j d m := shiftDir_ne_of_lt j d (by omega) (by omega) (by omega)
    have hpne : s.pos (shiftDir j d i) ≠ s.pos (shiftDir j d m) := fun h => hne (s.pos_inj h)
    have hlt := (s.pos (shiftDir j d i)).isLt
    have hval : (s.pos (shiftDir j d i)).val ≠ m := fun h => hpne (Fin.ext (h.trans hx.symm))
    omega
  -- First `m - 2` window steps:
  have hnonadj : ∀ i, 1 ≤ i → i ≤ m - 2 → G.adj (s.pos j) (s.pos (shiftDir j d i)) = false := by
    intro i h1 h2
    have hne : s.pos j ≠ s.pos (shiftDir j d i) := fun h =>
      shiftDir_ne_of_lt j d (by omega : 0 < m + 1) (by omega : i < m + 1) (by omega) (s.pos_inj h)
    rw [complN_KmMinusE_adj_false _ _ hne]
    exact ⟨hcar_lt, hlt_m i (by omega), by dsimp only [j]; omega, by dsimp only [j]; omega⟩
  have hw := window_chain_dir (by omega) G s d hdir (m - 2) (by omega) hnonadj
  rcases (⟨stepIter G (m - 2) s, rfl⟩ : ∃ s1, s1 = stepIter G (m - 2) s) with ⟨s1, hs1_def⟩
  have hs1_st : s1.stone = shiftDir j d (m - 2) := by rw [hs1_def]; exact hw.1
  have hs1_dir : s1.dir = d := by rw [hs1_def]; exact hw.2.1
  have hs1_car : s1.pos (shiftDir j d (m - 2)) = s.pos j := by rw [hs1_def]; exact hw.2.2.1
  have hs1_lt : ∀ i, i < m - 2 → s1.pos (shiftDir j d i) = s.pos (shiftDir j d (i + 1)) := by
    intro i hi; rw [hs1_def]; exact hw.2.2.2.1 i hi
  have hs1_gt : ∀ i, m - 2 < i → i < m + 1 → s1.pos (shiftDir j d i) = s.pos (shiftDir j d i) := by
    intro i h1 h2; rw [hs1_def]; exact hw.2.2.2.2.1 i h1 h2
  -- Next 3 flip steps across `x` (`flip_gap_steps` with `g = 1`!):
  have h1_nonadj : G.adj (s1.pos s1.stone) (s1.pos (shiftDir s1.stone d 1)) = false := by
    rw [hs1_st, hs1_car, shiftDir_add, show m - 2 + 1 = m - 1 from by omega,
        hs1_gt (m - 1) (by omega) (by omega)]
    have hne : s.pos j ≠ s.pos (shiftDir j d (m - 1)) := fun h =>
      shiftDir_ne_of_lt j d (by omega : 0 < m + 1) (by omega : m - 1 < m + 1) (by omega) (s.pos_inj h)
    rw [complN_KmMinusE_adj_false _ _ hne]
    exact ⟨hcar_lt, hlt_m (m - 1) (by omega), by dsimp only [j]; omega, by dsimp only [j]; omega⟩
  have h1_univ : ∀ i, 2 ≤ i → i ≤ 1 + 1 → m ≤ (s1.pos (shiftDir s1.stone d i)).val := by
    intro i h1 h2
    have hi2 : i = 2 := by omega
    rw [hi2, hs1_st, shiftDir_add, show m - 2 + 2 = m from by omega, hs1_gt m (by omega) (by omega), hx]
    omega
  have hf := flip_gap_steps hm (by omega : m ≤ m + 1) s1 d hs1_dir 1 (by omega) h1_nonadj h1_univ
  rcases (⟨stepIter G 3 s1, rfl⟩ : ∃ s2, s2 = stepIter G 3 s1) with ⟨s2, hs2_def⟩
  have hs2_eq : stepIter G (m + 1) s = s2 := by
    have hsum : m + 1 = (m - 2) + 3 := by omega
    conv => lhs; arg 2; rw [hsum]
    rw [stepIter_add, ← hs1_def, hs2_def]
  have hs2_st : s2.stone = shiftDir j d (m - 1) := by
    rw [hs2_def]; have h := hf.1; rw [hs1_st, shiftDir_add, show m - 2 + 1 = m - 1 from by omega] at h; exact h
  have hs2_dir : s2.dir = d := by rw [hs2_def]; exact hf.2.1
  have hs2_m2 : (s2.pos (shiftDir j d (m - 2))).val = m := by
    have h := hf.2.2.2.2.1 0 (by omega)
    rw [show stepIter G (3 * 1) s1 = s2 from hs2_def.symm, shiftDir_zero, hs1_st] at h
    have hlt := (s2.pos (shiftDir j d (m - 2))).isLt; omega
  have hs2_m1 : s2.pos (shiftDir j d (m - 1)) = s.pos (shiftDir j d (m - 1)) := by
    have h := hf.2.2.1
    rw [show stepIter G (3 * 1) s1 = s2 from hs2_def.symm, hs1_st, shiftDir_add,
        show m - 2 + 1 = m - 1 from by omega] at h
    simp only [Nat.mod_eq_of_lt (by omega : 1 < 2), show (1 : Nat) ≠ 0 from by omega, ↓reduceIte] at h
    rw [h, hs1_gt (m - 1) (by omega) (by omega)]
  have hs2_m : s2.pos (shiftDir j d m) = s.pos j := by
    have h := hf.2.2.2.1
    rw [show stepIter G (3 * 1) s1 = s2 from hs2_def.symm, hs1_st, shiftDir_add,
        show m - 2 + (1 + 1) = m from by omega] at h
    simp only [Nat.mod_eq_of_lt (by omega : 1 < 2), show (1 : Nat) ≠ 0 from by omega, ↓reduceIte] at h
    rw [h, hs1_car]
  have hs2_lt : ∀ i, i < m - 2 → s2.pos (shiftDir j d i) = s.pos (shiftDir j d (i + 1)) := by
    intro i hi
    have h := hf.2.2.2.2.2.1 (i + 3) (by omega) (by omega)
    rw [show stepIter G (3 * 1) s1 = s2 from hs2_def.symm, hs1_st, shiftDir_add,
        ← shiftDir_mod (by omega : 0 < m + 1)] at h
    have hmod : (m - 2 + (i + 3)) % (m + 1) = i := by
      have : m - 2 + (i + 3) = (m + 1) + i := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h
    exact h.trans (hs1_lt i hi)
  refine ⟨by rw [hs2_eq, hs2_st], by rw [hs2_eq, hs2_dir], ?_, ?_, ?_⟩
  · rw [hs2_eq, hs2_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < m + 1)]
    have hmod : (m - 1 + m) % (m + 1) = m - 2 := by
      have : m - 1 + m = (m + 1) + (m - 2) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; exact hs2_m2
  · intro i hi
    rw [hs2_eq, hs2_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < m + 1)]
    by_cases him : i = m - 1
    · rw [him]
      have hmod : (m - 1 + (m - 1 + 1) % m) % (m + 1) = m - 1 := by
        rw [show m - 1 + 1 = m from by omega, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      exact hs2_m1
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < m)]
      by_cases hi0 : i = 0
      · subst hi0
        rw [show m - 1 + 1 = m from by omega, Nat.mod_eq_of_lt (by omega)]
        exact hs2_m
      · have hmod : (m - 1 + (i + 1)) % (m + 1) = i - 1 := by
          have : m - 1 + (i + 1) = (m + 1) + (i - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hs2_lt (i - 1) (by omega), show i - 1 + 1 = i from by omega]
  · intro t ht
    by_cases htw : t < m - 2
    · have hmid := hw.2.2.2.2.2 t htw
      intro h01; unfold IsZeroOneSwap at h01
      rw [hmid.1] at h01
      rcases h01 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have hEq : stepIter G t s = stepIter G (t - (m - 2)) s1 := by
        rw [hs1_def, ← stepIter_add, show m - 2 + (t - (m - 2)) = t from by omega]
      rw [hEq]; exact hf.2.2.2.2.2.2 (t - (m - 2)) (by omega)

/-- Exact half-period `H = 3 + s_idx * (m + 3)` for any `IsZeroToOne` state `s0` in
`compl_{m+1}(K_m - e)` (`m ≥ 3`), where `s_idx ≤ m - 2` is the number of non-universal vertices
between `1` and `x = m` going in direction `!s0.dir` right after the `0-1` swap. -/
theorem compl_KmMinusE_m_plus_1_zeroToOne {m : Nat} (hm : 3 ≤ m) (s0 : State (m + 1))
    (h0 : IsZeroToOne s0) :
    let G := SimpleGraph.complN m (m + 1) (KmMinusE m)
    ∃ s_idx : Nat, s_idx ≤ m - 2 ∧
      ((refractStep G s0).pos (shiftDir s0.stone (!s0.dir) (s_idx + 1))).val = m ∧
      IsMinPeriod G s0 (6 + 2 * s_idx * (m + 3)) ∧
      IsContractible G s0 := by
  intro G
  let j := s0.stone
  let d := s0.dir
  let d' := !d
  let s1 := refractStep G s0
  have hadj0 : G.adj (s0.pos j) (s0.pos (shiftPos j d)) = true := by
    rw [complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s0.pos_inj h.symm))]
    exact Or.inr (Or.inr (Or.inl h0))
  have hs1_st : s1.stone = j := refractStep_stone_of_true G s0 hadj0
  have hs1_dir : s1.dir = d' := refractStep_dir_of_true G s0 hadj0
  have hs1_p0 : (s1.pos j).val = 1 := by
    change ((refractStep G s0).pos j).val = 1
    rw [refractStep_pos]; unfold State.swapAt; rw [if_pos rfl]; exact h0.2
  have hs1_pm : (s1.pos (shiftDir j d' m)).val = 0 := by
    have hm_eq : shiftDir j d' m = shiftPos j d := by
      have h := shiftDir_pred (n := m + 1) (by omega) j d'
      simp only [Nat.add_sub_cancel, d', Bool.not_not] at h; exact h
    rw [hm_eq]; change ((refractStep G s0).pos (shiftPos j d)).val = 0
    rw [refractStep_pos]; unfold State.swapAt
    rw [if_neg (shiftPos_ne_self (by omega) j d), if_pos rfl]; exact h0.1
  -- Find the unique offset `ix ∈ {1, ..., m - 1}` of `x = ⟨m, _⟩` in `s1`:
  let xm : Fin (m + 1) := ⟨m, by omega⟩
  rcases exists_shiftDir j (s1.inv xm) d' with ⟨ix, hix_lt, hix_eq⟩
  have hs1_x : (s1.pos (shiftDir j d' ix)).val = m := by
    rw [hix_eq, s1.right_inv]
  have hix_ne0 : ix ≠ 0 := by intro h; subst h; rw [shiftDir_zero] at hs1_x; omega
  have hix_nem : ix ≠ m := by intro h; subst h; omega
  let s_idx := ix - 1
  have hs_le : s_idx ≤ m - 2 := by omega
  have hs1_x' : (s1.pos (shiftDir j d' (s_idx + 1))).val = m := by
    rw [show s_idx + 1 = ix from by omega]; exact hs1_x
  -- Helper: any vertex at offset `i ≠ s_idx + 1` (`i < m + 1`) has val `< m`.
  have hs1_lt_m : ∀ i, i < m + 1 → i ≠ s_idx + 1 → (s1.pos (shiftDir j d' i)).val < m := by
    intro i hi hne
    have hpos_ne : s1.pos (shiftDir j d' i) ≠ s1.pos (shiftDir j d' (s_idx + 1)) := fun h =>
      shiftDir_ne_of_lt j d' hi (by omega) hne (s1.pos_inj h)
    have hlt := (s1.pos (shiftDir j d' i)).isLt
    have hval : (s1.pos (shiftDir j d' i)).val ≠ m := fun h => hpos_ne (Fin.ext (h.trans hs1_x'.symm))
    omega
  have hs1_ne01 : ∀ i, 1 ≤ i → i < m → i ≠ s_idx + 1 →
      (s1.pos (shiftDir j d' i)).val ≠ 0 ∧ (s1.pos (shiftDir j d' i)).val ≠ 1 := by
    intro i h1 h2 _
    refine ⟨?_, ?_⟩
    · intro hval
      have hpos : s1.pos (shiftDir j d' i) = s1.pos (shiftDir j d' m) := Fin.ext (hval.trans hs1_pm.symm)
      exact shiftDir_ne_of_lt j d' (by omega) (by omega) (by omega) (s1.pos_inj hpos)
    · intro hval
      have hpos : s1.pos (shiftDir j d' i) = s1.pos (shiftDir j d' 0) := Fin.ext (hval.trans hs1_p0.symm)
      exact shiftDir_ne_of_lt j d' (by omega) (by omega) (by omega) (s1.pos_inj hpos)
  refine ⟨s_idx, hs_le, hs1_x', ?_⟩
  by_cases hs0 : s_idx = 0
  · -- Case `s_idx = 0`: `x` is at offset `1` from `s1.stone`, giving a 6-cycle (`H = 3`).
    rw [hs0] at hs1_x' ⊢
    have hx1 : (s1.pos (shiftPos j d')).val = m := hs1_x'
    have hadj1 : G.adj (s1.pos s1.stone) (s1.pos (shiftPos s1.stone s1.dir)) = true := by
      rw [hs1_st, hs1_dir, complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d' (s1.pos_inj h.symm))]
      exact Or.inr (Or.inl (by omega))
    let s2 := refractStep G s1
    have hs2_st : s2.stone = j := (refractStep_stone_of_true G s1 hadj1).trans hs1_st
    have hs2_dir : s2.dir = d := by
      rw [refractStep_dir_of_true G s1 hadj1, hs1_dir]; dsimp only [d']; exact Bool.not_not d
    have hs2_p0 : (s2.pos j).val = m := by
      change ((refractStep G s1).pos j).val = m
      rw [refractStep_pos, hs1_st, hs1_dir]; unfold State.swapAt; rw [if_pos rfl]; exact hx1
    have hs2_p1 : (s2.pos (shiftPos j d')).val = 1 := by
      change ((refractStep G s1).pos (shiftPos j d')).val = 1
      rw [refractStep_pos, hs1_st, hs1_dir]; unfold State.swapAt
      rw [if_neg (shiftPos_ne_self (by omega) j d'), if_pos rfl]; exact hs1_p0
    have hpm_eq : shiftPos j d = shiftDir j d' m := by
      have h := shiftDir_pred (n := m + 1) (by omega) j d'
      simp only [Nat.add_sub_cancel, d', Bool.not_not] at h; exact h.symm
    have hne_d_d' : shiftPos j d ≠ shiftPos j d' := by
      rw [hpm_eq]; exact shiftDir_ne_of_lt j d' (by omega : m < m + 1) (by omega : 1 < m + 1) (by omega)
    have hs2_pm : (s2.pos (shiftPos j d)).val = 0 := by
      change ((refractStep G s1).pos (shiftPos j d)).val = 0
      rw [refractStep_pos, hs1_st, hs1_dir]; unfold State.swapAt
      rw [if_neg (shiftPos_ne_self (by omega) j d), if_neg hne_d_d', hpm_eq]; exact hs1_pm
    have hadj2 : G.adj (s2.pos s2.stone) (s2.pos (shiftPos s2.stone s2.dir)) = true := by
      rw [hs2_st, hs2_dir, complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s2.pos_inj h.symm))]
      exact Or.inl (by omega)
    let s3 := refractStep G s2
    have hs3_st : s3.stone = j := (refractStep_stone_of_true G s2 hadj2).trans hs2_st
    have hs3_dir : s3.dir = d' := by rw [refractStep_dir_of_true G s2 hadj2, hs2_dir]
    have hs3_p0 : (s3.pos j).val = 0 := by
      change ((refractStep G s2).pos j).val = 0
      rw [refractStep_pos, hs2_st, hs2_dir]; unfold State.swapAt; rw [if_pos rfl]; exact hs2_pm
    have hs3_p1 : (s3.pos (shiftPos j d')).val = 1 := by
      change ((refractStep G s2).pos (shiftPos j d')).val = 1
      rw [refractStep_pos, hs2_st, hs2_dir]; unfold State.swapAt
      rw [if_neg (shiftPos_ne_self (by omega) j d'), if_neg (Ne.symm hne_d_d')]; exact hs2_p1
    have hret := zero_one_return_theorem hm (by omega : m ≤ m + 1) s0 3 (by omega) h0
      (fun i h1 h2 => by
        match i, h1, h2 with
        | 1, _, _ =>
          change ¬ IsZeroOneSwap s1; intro h01; unfold IsZeroOneSwap at h01
          rw [hs1_st, hs1_dir] at h01; rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        | 2, _, _ =>
          change ¬ IsZeroOneSwap s2; intro h01; unfold IsZeroOneSwap at h01
          rw [hs2_st] at h01; rcases h01 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
      (by change IsZeroToOne s3; exact ⟨by rw [hs3_st]; exact hs3_p0, by rw [hs3_st, hs3_dir]; exact hs3_p1⟩)
      (by change s3.dir = !s0.dir; exact hs3_dir)
    simpa using hret.2
  · -- Case `1 ≤ s_idx ≤ m - 2`:
    -- Leg 1 (`s_idx - 1` windows + `3` flip across `x` = `s_idx + 2` steps from `s1`):
    have hw1 := window_chain_dir (by omega) G s1 d' hs1_dir (s_idx - 1) (by omega)
      (fun i h1 h2 => by
        rw [hs1_st]
        have hne : s1.pos j ≠ s1.pos (shiftDir j d' i) := fun h =>
          shiftDir_ne_of_lt j d' (by omega : 0 < m + 1) (by omega) (by omega) (s1.pos_inj h)
        rw [complN_KmMinusE_adj_false _ _ hne]
        have hne01 := hs1_ne01 i (by omega) (by omega) (by omega)
        exact ⟨by omega, hs1_lt_m i (by omega) (by omega), by omega, by omega⟩)
    rcases (⟨stepIter G (s_idx - 1) s1, rfl⟩ : ∃ s1w, s1w = stepIter G (s_idx - 1) s1) with ⟨s1w, hs1w_def⟩
    have hs1w_st : s1w.stone = shiftDir j d' (s_idx - 1) := by rw [hs1w_def, hw1.1, hs1_st]
    have hs1w_dir : s1w.dir = d' := by rw [hs1w_def, hw1.2.1]
    have hs1w_car : (s1w.pos (shiftDir j d' (s_idx - 1))).val = 1 := by
      rw [hs1w_def, ← hs1_st, hw1.2.2.1, hs1_st]; exact hs1_p0
    have hs1w_s : (s1w.pos (shiftDir j d' s_idx)).val < m ∧
        (s1w.pos (shiftDir j d' s_idx)).val ≠ 0 ∧ (s1w.pos (shiftDir j d' s_idx)).val ≠ 1 := by
      rw [hs1w_def, ← hs1_st, hw1.2.2.2.2.1 s_idx (by omega) (by omega), hs1_st]
      exact ⟨hs1_lt_m s_idx (by omega) (by omega), (hs1_ne01 s_idx (by omega) (by omega) (by omega)).1,
        (hs1_ne01 s_idx (by omega) (by omega) (by omega)).2⟩
    have hs1w_x : (s1w.pos (shiftDir j d' (s_idx + 1))).val = m := by
      rw [hs1w_def, ← hs1_st, hw1.2.2.2.2.1 (s_idx + 1) (by omega) (by omega), hs1_st]; exact hs1_x'
    have hs1w_0 : (s1w.pos (shiftDir j d' m)).val = 0 := by
      rw [hs1w_def, ← hs1_st, hw1.2.2.2.2.1 m (by omega) (by omega), hs1_st]; exact hs1_pm
    -- Flip across `x` (`flip_gap_steps` with `g = 1`):
    have hf1 := flip_gap_steps hm (by omega : m ≤ m + 1) s1w d' hs1w_dir 1 (by omega)
      (by
        rw [hs1w_st, shiftDir_add, show s_idx - 1 + 1 = s_idx from by omega]
        have hne : s1w.pos (shiftDir j d' (s_idx - 1)) ≠ s1w.pos (shiftDir j d' s_idx) := fun h =>
          shiftDir_ne_of_lt j d' (by omega) (by omega) (by omega) (s1w.pos_inj h)
        rw [complN_KmMinusE_adj_false _ _ hne]
        exact ⟨by omega, hs1w_s.1, by omega, by omega⟩)
      (fun i h1 h2 => by
        have hi2 : i = 2 := by omega
        rw [hi2, hs1w_st, shiftDir_add, show s_idx - 1 + 2 = s_idx + 1 from by omega, hs1w_x]; omega)
    rcases (⟨stepIter G 3 s1w, rfl⟩ : ∃ sA, sA = stepIter G 3 s1w) with ⟨sA, hsA_def⟩
    have hsA_eq : stepIter G (s_idx + 2) s1 = sA := by
      rw [show s_idx + 2 = (s_idx - 1) + 3 from by omega, stepIter_add, ← hs1w_def, ← hsA_def]
    have hsA_st : sA.stone = shiftDir j d' s_idx := by
      rw [hsA_def]; have h := hf1.1; rw [hs1w_st, shiftDir_add, show s_idx - 1 + 1 = s_idx from by omega] at h; exact h
    have hsA_dir : sA.dir = d' := by rw [hsA_def]; exact hf1.2.1
    have hsA_x : (sA.pos (shiftDir sA.stone d' m)).val = m := by
      rw [hsA_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < m + 1)]
      have hmod : (s_idx + m) % (m + 1) = s_idx - 1 := by
        have : s_idx + m = (m + 1) + (s_idx - 1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h := hf1.2.2.2.2.1 0 (by omega)
      rw [show stepIter G (3 * 1) s1w = sA from hsA_def.symm, shiftDir_zero, hs1w_st] at h
      have hlt := (sA.pos (shiftDir j d' (s_idx - 1))).isLt; omega
    have hsA_1 : (sA.pos (shiftDir sA.stone d' 1)).val = 1 := by
      rw [hsA_st, shiftDir_add]
      have h := hf1.2.2.2.1
      rw [show stepIter G (3 * 1) s1w = sA from hsA_def.symm, hs1w_st, shiftDir_add,
          show s_idx - 1 + (1 + 1) = s_idx + 1 from by omega] at h
      simp only [Nat.mod_eq_of_lt (by omega : 1 < 2), show (1 : Nat) ≠ 0 from by omega, ↓reduceIte] at h
      rw [h]; exact hs1w_car
    have hsA_0 : (sA.pos (shiftDir sA.stone d' (m - s_idx))).val = 0 := by
      rw [hsA_st, shiftDir_add, show s_idx + (m - s_idx) = m from by omega]
      have h := hf1.2.2.2.2.2.1 (m - s_idx + 1) (by omega) (by omega)
      rw [show stepIter G (3 * 1) s1w = sA from hsA_def.symm, hs1w_st, shiftDir_add,
          show s_idx - 1 + (m - s_idx + 1) = m from by omega] at h
      rw [h]; exact hs1w_0
    have hnot_leg1 : ∀ t, t < s_idx + 2 → ¬ IsZeroOneSwap (stepIter G t s1) := by
      intro t ht
      by_cases htw : t < s_idx - 1
      · have hmid := hw1.2.2.2.2.2 t htw
        intro h01; unfold IsZeroOneSwap at h01
        rw [hmid.1, hmid.2, hs1_st] at h01
        have hne01 := hs1_ne01 (t + 1) (by omega) (by omega) (by omega)
        rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · have hEq : stepIter G t s1 = stepIter G (t - (s_idx - 1)) s1w := by
          rw [hs1w_def, ← stepIter_add, show s_idx - 1 + (t - (s_idx - 1)) = t from by omega]
        rw [hEq]; exact hf1.2.2.2.2.2.2 (t - (s_idx - 1)) (by omega)
    -- Leg 2 (`s_idx` full revolutions from `sA`):
    have hrev : ∀ r, r ≤ s_idx →
        let sr := stepIter G (r * (m + 1)) sA
        sr.dir = d' ∧
        (sr.pos (shiftDir sr.stone d' m)).val = m ∧
        (sr.pos (shiftDir sr.stone d' (r + 1))).val = 1 ∧
        (sr.pos (shiftDir sr.stone d' ((m - s_idx + r) % m))).val = 0 ∧
        (∀ t, t < r * (m + 1) → ¬ IsZeroOneSwap (stepIter G t sA)) := by
      intro r hr
      induction r with
      | zero =>
        simp only [Nat.zero_mul, stepIter]
        refine ⟨hsA_dir, hsA_x, hsA_1, ?_, fun _ ht => absurd ht (by omega)⟩
        have hmod : (m - s_idx + 0) % m = m - s_idx := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; exact hsA_0
      | succ r ih =>
        rcases ih (by omega) with ⟨hr_dir, hr_x, hr_1, hr_0, hr_not⟩
        rcases (⟨stepIter G (r * (m + 1)) sA, rfl⟩ : ∃ sr, sr = stepIter G (r * (m + 1)) sA) with ⟨sr, hsr_def⟩
        rw [← hsr_def] at hr_dir hr_x hr_1 hr_0
        have hcar0 : (sr.pos sr.stone).val ≠ 0 := by
          intro h
          have hpos : sr.pos (shiftDir sr.stone d' 0) = sr.pos (shiftDir sr.stone d' ((m - s_idx + r) % m)) :=
            Fin.ext (h.trans hr_0.symm)
          have hmod : (m - s_idx + r) % m = m - s_idx + r := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hpos
          exact shiftDir_ne_of_lt sr.stone d' (by omega : 0 < m + 1) (by omega : m - s_idx + r < m + 1) (by omega) (sr.pos_inj hpos)
        have hcar1 : (sr.pos sr.stone).val ≠ 1 := by
          intro h
          have hpos : sr.pos (shiftDir sr.stone d' 0) = sr.pos (shiftDir sr.stone d' (r + 1)) :=
            Fin.ext (h.trans hr_1.symm)
          exact shiftDir_ne_of_lt sr.stone d' (by omega : 0 < m + 1) (by omega : r + 1 < m + 1) (by omega) (sr.pos_inj hpos)
        have hone := one_revolution_m_plus_1 hm sr d' hr_dir hr_x hcar0 hcar1
        have hstep_eq : stepIter G ((r + 1) * (m + 1)) sA = stepIter G (m + 1) sr := by
          rw [Nat.add_mul, Nat.one_mul, stepIter_add, ← hsr_def]
        refine ⟨by rw [hstep_eq]; exact hone.2.1, by rw [hstep_eq]; exact hone.2.2.1, ?_, ?_, ?_⟩
        · rw [hstep_eq]
          have h := hone.2.2.2.1 (r + 1) (by omega)
          rw [Nat.mod_eq_of_lt (by omega : r + 1 + 1 < m)] at h
          rw [h]; exact hr_1
        · rw [hstep_eq]
          have hmod1 : (m - s_idx + r) % m = m - s_idx + r := Nat.mod_eq_of_lt (by omega)
          have h := hone.2.2.2.1 (m - s_idx + r) (by omega)
          rw [show m - s_idx + r + 1 = m - s_idx + (r + 1) from by omega] at h
          rw [h, ← hmod1]; exact hr_0
        · intro t ht
          by_cases htr : t < r * (m + 1)
          · exact hr_not t htr
          · have hEq : stepIter G t sA = stepIter G (t - r * (m + 1)) sr := by
              rw [hsr_def, ← stepIter_add, show r * (m + 1) + (t - r * (m + 1)) = t from by omega]
            rw [Nat.add_mul, Nat.one_mul] at ht
            rw [hEq]; exact hone.2.2.2.2 (t - r * (m + 1)) (by omega)
    rcases hrev s_idx (Nat.le_refl _) with ⟨hB_dir, hB_x, hB_1, hB_0, hB_not⟩
    rcases (⟨stepIter G (s_idx * (m + 1)) sA, rfl⟩ : ∃ sB, sB = stepIter G (s_idx * (m + 1)) sA) with ⟨sB, hsB_def⟩
    rw [← hsB_def] at hB_dir hB_x hB_1 hB_0
    have hB_0' : (sB.pos sB.stone).val = 0 := by
      have hmod : (m - s_idx + s_idx) % m = 0 := by
        rw [show m - s_idx + s_idx = m from by omega, Nat.mod_self]
      rw [hmod, shiftDir_zero] at hB_0; exact hB_0
    -- Leg 3 (`s_idx` windows from `sB`, bringing `0` right in front of `1`):
    have hB_nonadj : ∀ i, 1 ≤ i → i ≤ s_idx → G.adj (sB.pos sB.stone) (sB.pos (shiftDir sB.stone d' i)) = false := by
      intro i h1 h2
      have hne : sB.pos sB.stone ≠ sB.pos (shiftDir sB.stone d' i) := fun h =>
        shiftDir_ne_of_lt sB.stone d' (by omega : 0 < m + 1) (by omega) (by omega) (sB.pos_inj h)
      have hne_x : (sB.pos (shiftDir sB.stone d' i)).val < m := by
        have h1' : sB.pos (shiftDir sB.stone d' i) ≠ sB.pos (shiftDir sB.stone d' m) := fun h =>
          shiftDir_ne_of_lt sB.stone d' (by omega) (by omega) (by omega) (sB.pos_inj h)
        have hlt := (sB.pos (shiftDir sB.stone d' i)).isLt
        have hv : (sB.pos (shiftDir sB.stone d' i)).val ≠ m := fun h => h1' (Fin.ext (h.trans hB_x.symm))
        omega
      have hne_1 : (sB.pos (shiftDir sB.stone d' i)).val ≠ 1 := fun h =>
        shiftDir_ne_of_lt sB.stone d' (by omega) (by omega) (by omega)
          (sB.pos_inj (Fin.ext (h.trans hB_1.symm)))
      rw [complN_KmMinusE_adj_false _ _ hne]
      exact ⟨by omega, hne_x, by omega, by omega⟩
    have hw3 := window_chain_dir (by omega) G sB d' hB_dir s_idx (by omega) hB_nonadj
    -- Assemble `H = 3 + s_idx * (m + 3)` and invoke `zero_one_return_theorem`!
    let H := 3 + s_idx * (m + 3)
    have hH_eq : stepIter G H s0 = stepIter G s_idx sB := by
      have hsum : H = 1 + (s_idx + 2) + s_idx * (m + 1) + s_idx := by
        dsimp only [H]; rw [Nat.mul_add, Nat.mul_add]; omega
      rw [hsum, stepIter_add, stepIter_add, stepIter_add]
      change stepIter G s_idx (stepIter G (s_idx * (m + 1)) (stepIter G (s_idx + 2) s1)) = _
      rw [hsA_eq, ← hsB_def]
    have hH_01 : IsZeroToOne (stepIter G H s0) := by
      rw [hH_eq]
      refine ⟨?_, ?_⟩
      · rw [hw3.1, hw3.2.2.1]; exact hB_0'
      · rw [hw3.1, hw3.2.1, ← shiftDir_succ, hw3.2.2.2.2.1 (s_idx + 1) (by omega) (by omega)]; exact hB_1
    have hH_dir : (stepIter G H s0).dir = !s0.dir := by
      rw [hH_eq, hw3.2.1]
    have hH_mid : ∀ i, 1 ≤ i → i < H → ¬ IsZeroOneSwap (stepIter G i s0) := by
      intro i h1 h2
      have h1' : stepIter G i s0 = stepIter G (i - 1) s1 := by
        have : i = 1 + (i - 1) := by omega
        conv => lhs; rw [this, stepIter_add]
        rfl
      rw [h1']
      by_cases hc1 : i - 1 < s_idx + 2
      · exact hnot_leg1 (i - 1) hc1
      · by_cases hc2 : i - 1 < (s_idx + 2) + s_idx * (m + 1)
        · have hEq : stepIter G (i - 1) s1 = stepIter G (i - 1 - (s_idx + 2)) sA := by
            rw [← hsA_eq, ← stepIter_add, show s_idx + 2 + (i - 1 - (s_idx + 2)) = i - 1 from by omega]
          rw [hEq]; exact hB_not (i - 1 - (s_idx + 2)) (by omega)
        · have hEq : stepIter G (i - 1) s1 = stepIter G (i - 1 - (s_idx + 2 + s_idx * (m + 1))) sB := by
            rw [hsB_def, ← hsA_eq, ← stepIter_add, ← stepIter_add,
                show (s_idx + 2) + (s_idx * (m + 1) + (i - 1 - (s_idx + 2 + s_idx * (m + 1)))) = i - 1 from by omega]
          rw [hEq]
          have hti : i - 1 - (s_idx + 2 + s_idx * (m + 1)) < s_idx := by
            dsimp only [H] at h2; rw [Nat.mul_add] at h2 ⊢; omega
          have hmid := hw3.2.2.2.2.2 _ hti
          intro h01; unfold IsZeroOneSwap at h01
          rw [hmid.1, hmid.2] at h01
          have hne_1 : (sB.pos (shiftDir sB.stone d' (i - 1 - (s_idx + 2 + s_idx * (m + 1)) + 1))).val ≠ 1 := fun h =>
            shiftDir_ne_of_lt sB.stone d' (by omega : i - 1 - (s_idx + 2 + s_idx * (m + 1)) + 1 < m + 1)
              (by omega : s_idx + 1 < m + 1) (by omega)
              (sB.pos_inj (Fin.ext (h.trans hB_1.symm)))
          rcases h01 with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    have hret := zero_one_return_theorem hm (by omega : m ≤ m + 1) s0 H (by dsimp [H]; omega)
      h0 hH_mid hH_01 hH_dir
    have h2H : 2 * H = 6 + 2 * s_idx * (m + 3) := by
      dsimp only [H]; rw [Nat.mul_add, Nat.mul_assoc]
    rw [h2H] at hret
    exact hret.2

/-- Every state `s` of `compl_{m+1}(K_m - e)` (`m ≥ 3`) reaches a `0-1` swap along its orbit. -/
theorem exists_zeroOneSwap_m_plus_1 {m : Nat} (hm : 3 ≤ m) (s : State (m + 1)) :
    ∃ t : Nat, IsZeroOneSwap (stepIter (SimpleGraph.complN m (m + 1) (KmMinusE m)) t s) := by
  let G := SimpleGraph.complN m (m + 1) (KmMinusE m)
  let xm : Fin (m + 1) := ⟨m, by omega⟩
  -- Step A: if `x = m` is immediately behind `s.stone`, then `s` hits a `0-1` swap!
  have hfrom_behind : ∀ (st : State (m + 1)) (d : Bool),
      st.dir = d → (st.pos (shiftDir st.stone d m)).val = m →
      ∃ t : Nat, IsZeroOneSwap (stepIter G t st) := by
    -- Helper: if `st.pos st.stone ∈ {0, 1}`, walk directly to its partner!
    have hfrom_01 : ∀ (st : State (m + 1)) (d : Bool),
        st.dir = d → (st.pos (shiftDir st.stone d m)).val = m →
        ((st.pos st.stone).val = 0 ∨ (st.pos st.stone).val = 1) →
        ∃ t : Nat, IsZeroOneSwap (stepIter G t st) := by
      intro st d hd hx h01
      let partner : Fin (m + 1) := if (st.pos st.stone).val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      rcases exists_shiftDir st.stone (st.inv partner) d with ⟨ip, hip_lt, hip_eq⟩
      have hst_ip : st.pos (shiftDir st.stone d ip) = partner := by rw [hip_eq, st.right_inv]
      have hip_ne0 : ip ≠ 0 := by
        intro h; subst h; rw [shiftDir_zero] at hst_ip
        rcases h01 with h0 | h1
        · simp [partner, h0] at hst_ip; have := congrArg Fin.val hst_ip; dsimp at this; omega
        · simp [partner, h1] at hst_ip; have := congrArg Fin.val hst_ip; dsimp at this; omega
      have hip_nem : ip ≠ m := by
        intro h; subst h
        have hval := congrArg Fin.val hst_ip
        rcases h01 with h0 | h1
        · simp [partner, h0, hx] at hval; omega
        · simp [partner, h1, hx] at hval; omega
      have hw := window_chain_dir (by omega) G st d hd (ip - 1) (by omega)
        (fun i h1 h2 => by
          have hne : st.pos st.stone ≠ st.pos (shiftDir st.stone d i) := fun h =>
            shiftDir_ne_of_lt st.stone d (by omega : 0 < m + 1) (by omega) (by omega) (st.pos_inj h)
          have hlt_i : (st.pos (shiftDir st.stone d i)).val < m := by
            have h1' : st.pos (shiftDir st.stone d i) ≠ st.pos (shiftDir st.stone d m) := fun h =>
              shiftDir_ne_of_lt st.stone d (by omega) (by omega) (by omega) (st.pos_inj h)
            have hlt := (st.pos (shiftDir st.stone d i)).isLt
            have hv : (st.pos (shiftDir st.stone d i)).val ≠ m := fun h => h1' (Fin.ext (h.trans hx.symm))
            omega
          have hne_p : st.pos (shiftDir st.stone d i) ≠ partner := fun h =>
            shiftDir_ne_of_lt st.stone d (by omega) (by omega) (by omega)
              (st.pos_inj (h.trans hst_ip.symm))
          rw [complN_KmMinusE_adj_false _ _ hne]
          rcases h01 with h0 | h1'
          · refine ⟨by omega, hlt_i, ?_, by omega⟩
            rintro ⟨_, hv1⟩; apply hne_p; apply Fin.ext; simp [partner, h0, hv1]
          · refine ⟨by omega, hlt_i, by omega, ?_⟩
            rintro ⟨_, hv0⟩; apply hne_p; apply Fin.ext; simp [partner, h1', hv0])
      refine ⟨ip - 1, ?_⟩
      unfold IsZeroOneSwap
      rw [hw.1, hw.2.1, ← shiftDir_succ, show ip - 1 + 1 = ip from by omega,
          hw.2.2.1, hw.2.2.2.2.1 ip (by omega) (by omega), hst_ip]
      rcases h01 with h0 | h1'
      · left; exact ⟨h0, by simp [partner, h0]⟩
      · right; exact ⟨h1', by simp [partner, h1']⟩
    -- Induction on `dist = (m - pos0) % m` (number of revolutions until `0` reaches index `0`)!
    have hind : ∀ (k : Nat) (st : State (m + 1)) (d : Bool),
        st.dir = d → (st.pos (shiftDir st.stone d m)).val = m →
        ∀ pos0, pos0 < m → (st.pos (shiftDir st.stone d pos0)).val = 0 →
        (m - pos0) % m = k →
        ∃ t : Nat, IsZeroOneSwap (stepIter G t st) := by
      intro k
      induction k with
      | zero =>
        intro st d hd hx pos0 hpos0_lt hpos0 hk
        have hpos0_eq : pos0 = 0 := by
          by_cases h0 : pos0 = 0
          · exact h0
          · rw [Nat.mod_eq_of_lt (by omega : m - pos0 < m)] at hk; omega
        subst hpos0_eq
        exact hfrom_01 st d hd hx (Or.inl hpos0)
      | succ k ih =>
        intro st d hd hx pos0 hpos0_lt hpos0 hk
        by_cases hcar0 : (st.pos st.stone).val = 0
        · exact hfrom_01 st d hd hx (Or.inl hcar0)
        by_cases hcar1 : (st.pos st.stone).val = 1
        · exact hfrom_01 st d hd hx (Or.inr hcar1)
        have hone := one_revolution_m_plus_1 hm st d hd hx hcar0 hcar1
        have hpos0_ne0 : pos0 ≠ 0 := by intro h; subst h; rw [shiftDir_zero] at hpos0; exact hcar0 hpos0
        have hk_eq : m - pos0 = k + 1 := by
          rw [Nat.mod_eq_of_lt (by omega : m - pos0 < m)] at hk; exact hk
        have hnext_pos0 : ((stepIter G (m + 1) st).pos
            (shiftDir (stepIter G (m + 1) st).stone d ((pos0 + 1) % m))).val = 0 := by
          rw [hone.2.2.2.1 pos0 hpos0_lt]; exact hpos0
        have hnext_dist : (m - (pos0 + 1) % m) % m = k := by
          by_cases htop : pos0 + 1 = m
          · rw [htop, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : pos0 + 1 < m), Nat.mod_eq_of_lt (by omega : m - (pos0 + 1) < m)]
            omega
        rcases ih (stepIter G (m + 1) st) d hone.2.1 hone.2.2.1 ((pos0 + 1) % m)
            (Nat.mod_lt _ (by omega)) hnext_pos0 hnext_dist with ⟨t, ht⟩
        exact ⟨m + 1 + t, by rw [stepIter_add]; exact ht⟩
    intro st d hd hx
    let v0 : Fin (m + 1) := ⟨0, by omega⟩
    rcases exists_shiftDir st.stone (st.inv v0) d with ⟨pos0, hpos0_lt, hpos0_eq⟩
    have hval0 : (st.pos (shiftDir st.stone d pos0)).val = 0 := by rw [hpos0_eq, st.right_inv]
    have hpos0_nem : pos0 ≠ m := by intro h; subst h; omega
    exact hind ((m - pos0) % m) st d hd hx pos0 (by omega) hval0 rfl
  -- Step B: From ANY state `s`, reach either a `0-1` swap or a state with `x = m` behind the stone!
  let j := s.stone
  let d := s.dir
  rcases exists_shiftDir j (s.inv xm) d with ⟨ix, hix_lt, hix_eq⟩
  have hs_x : (s.pos (shiftDir j d ix)).val = m := by rw [hix_eq, s.right_inv]
  by_cases hix_m : ix = m
  · subst hix_m; exact hfrom_behind s d rfl hs_x
  by_cases hix_0 : ix = 0
  · -- `x` is at `s.stone`: 1 step puts `x` immediately behind `s1.stone` (in direction `!d`)!
    subst hix_0; rw [shiftDir_zero] at hs_x
    have hadj : G.adj (s.pos j) (s.pos (shiftPos j d)) = true := by
      rw [complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s.pos_inj h.symm))]
      exact Or.inl (by omega)
    let s1 := refractStep G s
    have hs1_st : s1.stone = j := refractStep_stone_of_true G s hadj
    have hs1_dir : s1.dir = !d := refractStep_dir_of_true G s hadj
    have hback : shiftDir j (!d) m = shiftPos j d := by
      have h := shiftDir_pred (n := m + 1) (by omega) j (!d)
      simp only [Nat.add_sub_cancel, Bool.not_not] at h; exact h
    have hs1_x : (s1.pos (shiftDir s1.stone (!d) m)).val = m := by
      rw [hs1_st, hback]; change ((refractStep G s).pos (shiftPos j d)).val = m
      rw [refractStep_pos]; unfold State.swapAt
      rw [if_neg (shiftPos_ne_self (by omega) j d), if_pos rfl]; exact hs_x
    rcases hfrom_behind s1 (!d) hs1_dir hs1_x with ⟨t, ht⟩
    exact ⟨1 + t, by rw [stepIter_add]; exact ht⟩
  by_cases hix_1 : ix = 1
  · -- `x` is at `shiftPos j d`: 2 steps put `x` behind `s2.stone`!
    subst hix_1; rw [shiftDir_one] at hs_x
    have hadj1 : G.adj (s.pos j) (s.pos (shiftPos j d)) = true := by
      rw [complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s.pos_inj h.symm))]
      exact Or.inr (Or.inl (by omega))
    let s1 := refractStep G s
    have hs1_st : s1.stone = j := refractStep_stone_of_true G s hadj1
    have hs1_dir : s1.dir = !d := refractStep_dir_of_true G s hadj1
    have hs1_x0 : (s1.pos j).val = m := by
      change ((refractStep G s).pos j).val = m
      rw [refractStep_pos]; unfold State.swapAt; rw [if_pos rfl]; exact hs_x
    have hadj2 : G.adj (s1.pos s1.stone) (s1.pos (shiftPos s1.stone s1.dir)) = true := by
      rw [hs1_st, hs1_dir, complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j (!d) (s1.pos_inj h.symm))]
      exact Or.inl (by omega)
    let s2 := refractStep G s1
    have hs2_st : s2.stone = j := (refractStep_stone_of_true G s1 hadj2).trans hs1_st
    have hs2_dir : s2.dir = d := by rw [refractStep_dir_of_true G s1 hadj2, hs1_dir, Bool.not_not]
    have hback : shiftDir j d m = shiftPos j (!d) := by
      have h := shiftDir_pred (n := m + 1) (by omega) j d
      simp only [Nat.add_sub_cancel] at h; exact h
    have hs2_x : (s2.pos (shiftDir s2.stone d m)).val = m := by
      rw [hs2_st, hback]; change ((refractStep G s1).pos (shiftPos j (!d))).val = m
      rw [refractStep_pos, hs1_st, hs1_dir]; unfold State.swapAt
      rw [if_neg (shiftPos_ne_self (by omega) j (!d)), if_pos rfl]; exact hs1_x0
    rcases hfrom_behind s2 d hs2_dir hs2_x with ⟨t, ht⟩
    exact ⟨2 + t, by rw [stepIter_add]; exact ht⟩
  · -- `2 ≤ ix ≤ m - 1`: either `s.pos j` meets its `0-1` partner before `x`, or flips across `x`!
    have hlt_m : ∀ i, i < ix → (s.pos (shiftDir j d i)).val < m := by
      intro i hi
      have h1 : s.pos (shiftDir j d i) ≠ s.pos (shiftDir j d ix) := fun h =>
        shiftDir_ne_of_lt j d (by omega) (by omega) (by omega) (s.pos_inj h)
      have hlt := (s.pos (shiftDir j d i)).isLt
      have hv : (s.pos (shiftDir j d i)).val ≠ m := fun h => h1 (Fin.ext (h.trans hs_x.symm))
      omega
    -- Check if there is a `1 ≤ k < ix` with `G.adj (s.pos j) (s.pos (shiftDir j d k)) = true`:
    by_cases hhit : ∃ k, 1 ≤ k ∧ k < ix ∧ G.adj (s.pos j) (s.pos (shiftDir j d k)) = true
    · -- Take the smallest such `k` (actually there is at most ONE such `k` since `s.pos j < m`!):
      rcases hhit with ⟨k, hk1, hk2, hkad⟩
      have huniq : ∀ i, 1 ≤ i → i < k → G.adj (s.pos j) (s.pos (shiftDir j d i)) = false := by
        intro i h1 h2
        have hne : s.pos j ≠ s.pos (shiftDir j d i) := fun h =>
          shiftDir_ne_of_lt j d (by omega : 0 < m + 1) (by omega) (by omega) (s.pos_inj h)
        have hnek : s.pos j ≠ s.pos (shiftDir j d k) := fun h =>
          shiftDir_ne_of_lt j d (by omega : 0 < m + 1) (by omega) (by omega) (s.pos_inj h)
        rw [complN_KmMinusE_adj _ _ hnek] at hkad
        have hlt_j : (s.pos j).val < m := by have := hlt_m 0 (by omega); rw [shiftDir_zero] at this; exact this
        have hlt_k := hlt_m k hk2
        have hlt_i := hlt_m i (by omega)
        rw [complN_KmMinusE_adj_false _ _ hne]
        have hne_ik : s.pos (shiftDir j d i) ≠ s.pos (shiftDir j d k) := fun h =>
          shiftDir_ne_of_lt j d (by omega) (by omega) (by omega) (s.pos_inj h)
        rcases hkad with h | h | ⟨hj0, hk1'⟩ | ⟨hj1, hk0⟩
        · omega
        · omega
        · refine ⟨hlt_j, hlt_i, fun ⟨_, hi1⟩ => hne_ik (Fin.ext (hi1.trans hk1'.symm)), by omega⟩
        · refine ⟨hlt_j, hlt_i, by omega, fun ⟨_, hi0⟩ => hne_ik (Fin.ext (hi0.trans hk0.symm))⟩
      have hw := window_chain_dir (by omega) G s d rfl (k - 1) (by omega)
        (fun i h1 h2 => huniq i h1 (by omega))
      refine ⟨k - 1, ?_⟩
      unfold IsZeroOneSwap
      rw [hw.1, hw.2.1, ← shiftDir_succ, show k - 1 + 1 = k from by omega,
          hw.2.2.1, hw.2.2.2.2.1 k (by omega) (by omega)]
      have hnek : s.pos j ≠ s.pos (shiftDir j d k) := fun h =>
        shiftDir_ne_of_lt j d (by omega : 0 < m + 1) (by omega) (by omega) (s.pos_inj h)
      rw [complN_KmMinusE_adj _ _ hnek] at hkad
      have hlt_j : (s.pos j).val < m := by have := hlt_m 0 (by omega); rw [shiftDir_zero] at this; exact this
      have hlt_k := hlt_m k hk2
      rcases hkad with h | h | h | h
      · omega
      · omega
      · exact Or.inl h
      · exact Or.inr h
    · -- No `k < ix` is adjacent to `s.pos j`: walk `ix - 2` windows then flip across `x` (`3` steps)!
      have hnonadj : ∀ i, 1 ≤ i → i ≤ ix - 1 → G.adj (s.pos j) (s.pos (shiftDir j d i)) = false := by
        intro i h1 h2
        cases hc : G.adj (s.pos j) (s.pos (shiftDir j d i))
        · rfl
        · exact absurd ⟨i, h1, by omega, hc⟩ hhit
      have hw := window_chain_dir (by omega) G s d rfl (ix - 2) (by omega)
        (fun i h1 h2 => hnonadj i h1 (by omega))
      rcases (⟨stepIter G (ix - 2) s, rfl⟩ : ∃ sw, sw = stepIter G (ix - 2) s) with ⟨sw, hsw_def⟩
      have hsw_st : sw.stone = shiftDir j d (ix - 2) := by rw [hsw_def, hw.1]
      have hsw_dir : sw.dir = d := by rw [hsw_def, hw.2.1]
      have hf := flip_gap_steps hm (by omega : m ≤ m + 1) sw d hsw_dir 1 (by omega)
        (by
          rw [hsw_st, shiftDir_add, show ix - 2 + 1 = ix - 1 from by omega,
              hsw_def, hw.2.2.1, hw.2.2.2.2.1 (ix - 1) (by omega) (by omega)]
          exact hnonadj (ix - 1) (by omega) (by omega))
        (fun i h1 h2 => by
          have hi2 : i = 2 := by omega
          rw [hi2, hsw_st, shiftDir_add, show ix - 2 + 2 = ix from by omega,
              hsw_def, hw.2.2.2.2.1 ix (by omega) (by omega), hs_x]; omega)
      rcases (⟨stepIter G 3 sw, rfl⟩ : ∃ sf, sf = stepIter G 3 sw) with ⟨sf, hsf_def⟩
      have hsf_st : sf.stone = shiftDir j d (ix - 1) := by
        rw [hsf_def]; have h := hf.1; rw [hsw_st, shiftDir_add, show ix - 2 + 1 = ix - 1 from by omega] at h; exact h
      have hsf_dir : sf.dir = d := by rw [hsf_def]; exact hf.2.1
      have hsf_x : (sf.pos (shiftDir sf.stone d m)).val = m := by
        rw [hsf_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < m + 1)]
        have hmod : (ix - 1 + m) % (m + 1) = ix - 2 := by
          have : ix - 1 + m = (m + 1) + (ix - 2) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have h := hf.2.2.2.2.1 0 (by omega)
        rw [← hsf_def, shiftDir_zero, hsw_st] at h
        have hlt := (sf.pos (shiftDir j d (ix - 2))).isLt; omega
      rcases hfrom_behind sf d hsf_dir hsf_x with ⟨t, ht⟩
      exact ⟨(ix - 2) + 3 + t, by rw [stepIter_add, stepIter_add, ← hsw_def, ← hsf_def]; exact ht⟩

/-- **Theorem 4 (Part 1 — `n = m + 1` Ensnaring)**:
For every `m ≥ 3`, `compl_{m+1}(K_m - e)` is ensnaring. -/
theorem compl_KmMinusE_m_plus_1_ensnaring {m : Nat} (hm : 3 ≤ m) :
    IsEnsnaring (SimpleGraph.complN m (m + 1) (KmMinusE m)) := by
  let G := SimpleGraph.complN m (m + 1) (KmMinusE m)
  intro s
  rcases exists_zeroOneSwap_m_plus_1 hm s with ⟨t, ht⟩
  rw [← isContractible_stepIter_iff (by omega) G s t]
  rcases ht with h01 | h10
  · rcases compl_KmMinusE_m_plus_1_zeroToOne hm (stepIter G t s) h01 with ⟨_, _, _, _, hcon⟩
    exact hcon
  · let σ := swap01 (by omega : 2 ≤ m + 1)
    have hinv := swap01_involution (by omega : 2 ≤ m + 1)
    have hauto := swap01_adj (m := m) (n := m + 1) (by omega) (by omega)
    rw [← isContractible_applyInvolution (by omega) G σ hinv hauto]
    have h01' : IsZeroToOne (applyInvolution σ hinv (stepIter G t s)) := by
      refine ⟨?_, ?_⟩
      · dsimp only [applyInvolution, σ, swap01]
        rw [if_neg (by rw [h10.1]; omega), if_pos h10.1]
      · dsimp only [applyInvolution, σ, swap01]
        rw [if_pos h10.2]
    rcases compl_KmMinusE_m_plus_1_zeroToOne hm _ h01' with ⟨_, _, _, _, hcon⟩
    exact hcon

/-- Explicit witness state in `compl_{m+1}(K_m - e)` realizing minimal period
`6 + 2 * s_idx * (m + 3)` for any `s_idx ≤ m - 2`. -/
private def witnessState_m_plus_1 {m : Nat} (hm : 3 ≤ m) (s_idx : Nat) (hs : s_idx ≤ m - 2) :
    State (m + 1) :=
  -- Swap `0 ↔ 1`, then swap `(s_idx + 2) ↔ m` (disjoint since `s_idx + 2 ≥ 2`!).
  let f : Fin (m + 1) → Fin (m + 1) := fun p =>
    if p.val = 0 then ⟨1, by omega⟩
    else if p.val = 1 then ⟨0, by omega⟩
    else if p.val = s_idx + 2 then ⟨m, by omega⟩
    else if p.val = m then ⟨s_idx + 2, by omega⟩
    else p
  have hf_inv : ∀ p, f (f p) = p := by
    intro p; dsimp only [f]
    by_cases h0 : p.val = 0
    · rw [if_pos h0, if_neg (by dsimp; omega), if_pos rfl]; exact Fin.ext h0.symm
    rw [if_neg h0]
    by_cases h1 : p.val = 1
    · rw [if_pos h1, if_pos rfl]; exact Fin.ext h1.symm
    rw [if_neg h1]
    by_cases h2 : p.val = s_idx + 2
    · rw [if_pos h2, if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
      by_cases hsm : s_idx + 2 = m
      · rw [if_pos hsm.symm]; exact Fin.ext (by dsimp only; omega)
      · rw [if_neg (Ne.symm hsm), if_pos rfl]; exact Fin.ext h2.symm
    rw [if_neg h2]
    by_cases h3 : p.val = m
    · rw [if_pos h3, if_neg (by dsimp; omega), if_neg (by dsimp; omega), if_pos rfl]
      exact Fin.ext h3.symm
    rw [if_neg h3, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
  { pos := f, inv := f, left_inv := hf_inv, right_inv := hf_inv
    stone := ⟨1, by omega⟩, dir := false }

/-- **Theorem 4 (Part 2 — Exact Orbit-Size Spectrum of `compl_{m+1}(K_m - e)`)**:
For every `m ≥ 3`, the set of minimal orbit sizes of `compl_{m+1}(K_m - e)` is **exactly**
`{6 + 2 * s * (m + 3) | s ≤ m - 2}`:
1. Every state `s` has minimal period `6 + 2 * k * (m + 3)` for some `k ≤ m - 2`.
2. For every `k ≤ m - 2`, there exists a state `s` with minimal period `6 + 2 * k * (m + 3)`. -/
theorem compl_KmMinusE_orbit_spectrum {m : Nat} (hm : 3 ≤ m) :
    let G := SimpleGraph.complN m (m + 1) (KmMinusE m)
    (∀ s : State (m + 1), ∃ k : Nat, k ≤ m - 2 ∧ IsMinPeriod G s (6 + 2 * k * (m + 3))) ∧
    (∀ k : Nat, k ≤ m - 2 → ∃ s : State (m + 1), IsMinPeriod G s (6 + 2 * k * (m + 3))) := by
  intro G
  constructor
  · intro s
    rcases exists_zeroOneSwap_m_plus_1 hm s with ⟨t, ht⟩
    rcases ht with h01 | h10
    · rcases compl_KmMinusE_m_plus_1_zeroToOne hm (stepIter G t s) h01 with ⟨k, hk, _, hmin, _⟩
      exact ⟨k, hk, (isMinPeriod_stepIter_iff G s t (6 + 2 * k * (m + 3))).mp hmin⟩
    · let σ := swap01 (by omega : 2 ≤ m + 1)
      have hinv := swap01_involution (by omega : 2 ≤ m + 1)
      have hauto := swap01_adj (m := m) (n := m + 1) (by omega) (by omega)
      have h01' : IsZeroToOne (applyInvolution σ hinv (stepIter G t s)) := by
        refine ⟨?_, ?_⟩
        · dsimp only [applyInvolution, σ, swap01]
          rw [if_neg (by rw [h10.1]; omega), if_pos h10.1]
        · dsimp only [applyInvolution, σ, swap01]
          rw [if_pos h10.2]
      rcases compl_KmMinusE_m_plus_1_zeroToOne hm _ h01' with ⟨k, hk, _, hmin, _⟩
      rw [isMinPeriod_applyInvolution G σ hinv hauto] at hmin
      exact ⟨k, hk, (isMinPeriod_stepIter_iff G s t (6 + 2 * k * (m + 3))).mp hmin⟩
  · intro k hk
    let s0 := witnessState_m_plus_1 hm k hk
    have hshift0 : shiftPos s0.stone s0.dir = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp only [s0, witnessState_m_plus_1]
      rw [shiftPos_false_val, show 1 + (m + 1) - 1 = m + 1 from by omega, Nat.mod_self]
    have h01 : IsZeroToOne s0 := by
      refine ⟨?_, ?_⟩
      · dsimp only [s0, witnessState_m_plus_1]; simp
      · rw [hshift0]; dsimp only [s0, witnessState_m_plus_1]; simp
    rcases compl_KmMinusE_m_plus_1_zeroToOne hm s0 h01 with ⟨k', hk', hpos_x, hmin, _⟩
    -- Show `k' = k` because `x = m` sits at `shiftDir s0.stone (!s0.dir) (k + 1) = ⟨k + 2, _⟩`!
    have hpos_k : ((refractStep G s0).pos (shiftDir s0.stone (!s0.dir) (k + 1))).val = m := by
      have hsd : shiftDir s0.stone (!s0.dir) (k + 1) = ⟨k + 2, by omega⟩ := by
        change shiftDir s0.stone true (k + 1) = ⟨k + 2, by omega⟩
        rw [shiftDir_true]
        apply Fin.ext; unfold shiftCW; dsimp only [s0, witnessState_m_plus_1]
        rw [show 1 + (k + 1) = k + 2 from by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hsd, refractStep_pos]; unfold State.swapAt
      rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp [s0, witnessState_m_plus_1] at this; omega),
          if_neg (by rw [hshift0]; intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      dsimp only [s0, witnessState_m_plus_1]
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    have hkk' : k' = k := by
      have heq := (refractStep G s0).pos_inj (Fin.ext (hpos_x.trans hpos_k.symm))
      have hinj := shiftDir_inj_of_lt s0.stone (!s0.dir) (by omega : k' + 1 < m + 1)
        (by omega : k + 1 < m + 1) heq
      omega
    rw [hkk'] at hmin
    exact ⟨s0, hmin⟩

/-! ### Section 6: `m = 3` and `m = 4` with Odd Number of Universal Vertices (`k = 2r + 1`) -/

/-- Shared 6-cycle helper: in `compl_n(K_m - e)` (`m ≥ 3, n ≥ m + 1`), if `s0` satisfies
`IsZeroToOne s0` and the vertex immediately after the `0-1` refraction is universal (`≥ m`),
then `s0` has a contractible 6-cycle (`H = 3`). -/
private theorem zeroToOne_univ_next_contractible {m n : Nat} (hm : 3 ≤ m) (hmn : m + 1 ≤ n)
    (s0 : State n) (h0 : IsZeroToOne s0)
    (huniv : m ≤ ((refractStep (SimpleGraph.complN m n (KmMinusE m)) s0).pos
      (shiftPos s0.stone (!s0.dir))).val) :
    IsContractible (SimpleGraph.complN m n (KmMinusE m)) s0 := by
  let G := SimpleGraph.complN m n (KmMinusE m)
  let j := s0.stone
  let d := s0.dir
  let d' := !d
  let s1 := refractStep G s0
  have hadj0 : G.adj (s0.pos j) (s0.pos (shiftPos j d)) = true := by
    rw [complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s0.pos_inj h.symm))]
    exact Or.inr (Or.inr (Or.inl h0))
  have hs1_st : s1.stone = j := refractStep_stone_of_true G s0 hadj0
  have hs1_dir : s1.dir = d' := refractStep_dir_of_true G s0 hadj0
  have hs1_p0 : (s1.pos j).val = 1 := by
    change ((refractStep G s0).pos j).val = 1
    rw [refractStep_pos]; unfold State.swapAt; rw [if_pos rfl]; exact h0.2
  have hs1_pd : (s1.pos (shiftPos j d)).val = 0 := by
    change ((refractStep G s0).pos (shiftPos j d)).val = 0
    rw [refractStep_pos]; unfold State.swapAt
    rw [if_neg (shiftPos_ne_self (by omega) j d), if_pos rfl]; exact h0.1
  have hadj1 : G.adj (s1.pos s1.stone) (s1.pos (shiftPos s1.stone s1.dir)) = true := by
    rw [hs1_st, hs1_dir, complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d' (s1.pos_inj h.symm))]
    exact Or.inr (Or.inl huniv)
  let s2 := refractStep G s1
  have hs2_st : s2.stone = j := (refractStep_stone_of_true G s1 hadj1).trans hs1_st
  have hs2_dir : s2.dir = d := by rw [refractStep_dir_of_true G s1 hadj1, hs1_dir]; exact Bool.not_not d
  have hs2_p0 : m ≤ (s2.pos j).val := by
    change m ≤ ((refractStep G s1).pos j).val
    rw [refractStep_pos, hs1_st, hs1_dir]; unfold State.swapAt; rw [if_pos rfl]; exact huniv
  have hs2_p1 : (s2.pos (shiftPos j d')).val = 1 := by
    change ((refractStep G s1).pos (shiftPos j d')).val = 1
    rw [refractStep_pos, hs1_st, hs1_dir]; unfold State.swapAt
    rw [if_neg (shiftPos_ne_self (by omega) j d'), if_pos rfl]; exact hs1_p0
  have hne_d_d' : shiftPos j d ≠ shiftPos j d' := by
    have h1 := shiftDir_pred (n := n) (by omega) j d'
    have h2 : shiftDir j d' (n - 1) = shiftPos j d := by
      simp only [d', Bool.not_not] at h1; exact h1
    rw [← h2]; exact shiftDir_ne_of_lt j d' (by omega : n - 1 < n) (by omega : 1 < n) (by omega)
  have hs2_pd : (s2.pos (shiftPos j d)).val = 0 := by
    change ((refractStep G s1).pos (shiftPos j d)).val = 0
    rw [refractStep_pos, hs1_st, hs1_dir]; unfold State.swapAt
    rw [if_neg (shiftPos_ne_self (by omega) j d), if_neg hne_d_d']; exact hs1_pd
  have hadj2 : G.adj (s2.pos s2.stone) (s2.pos (shiftPos s2.stone s2.dir)) = true := by
    rw [hs2_st, hs2_dir, complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s2.pos_inj h.symm))]
    exact Or.inl hs2_p0
  let s3 := refractStep G s2
  have hs3_st : s3.stone = j := (refractStep_stone_of_true G s2 hadj2).trans hs2_st
  have hs3_dir : s3.dir = d' := by rw [refractStep_dir_of_true G s2 hadj2, hs2_dir]
  have hs3_p0 : (s3.pos j).val = 0 := by
    change ((refractStep G s2).pos j).val = 0
    rw [refractStep_pos, hs2_st, hs2_dir]; unfold State.swapAt; rw [if_pos rfl]; exact hs2_pd
  have hs3_p1 : (s3.pos (shiftPos j d')).val = 1 := by
    change ((refractStep G s2).pos (shiftPos j d')).val = 1
    rw [refractStep_pos, hs2_st, hs2_dir]; unfold State.swapAt
    rw [if_neg (shiftPos_ne_self (by omega) j d'), if_neg (Ne.symm hne_d_d')]; exact hs2_p1
  have hret := zero_one_return_theorem hm (by omega : m ≤ n) s0 3 (by omega) h0
    (fun i h1 h2 => by
      match i, h1, h2 with
      | 1, _, _ =>
        change ¬ IsZeroOneSwap s1; intro h01; unfold IsZeroOneSwap at h01
        rw [hs1_st, hs1_dir] at h01
        have hu : m ≤ (s1.pos (shiftPos j d')).val := huniv
        rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      | 2, _, _ =>
        change ¬ IsZeroOneSwap s2; intro h01; unfold IsZeroOneSwap at h01
        rw [hs2_st] at h01; rcases h01 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
    (by change IsZeroToOne s3; exact ⟨by rw [hs3_st]; exact hs3_p0, by rw [hs3_st, hs3_dir]; exact hs3_p1⟩)
    (by change s3.dir = !s0.dir; exact hs3_dir)
  exact hret.2.2

/-- Prerefractive macro-state predicate for `compl_{3+k}(K_3 - e)`. -/
private def IsMacro3 {k : Nat} (s : State (3 + k)) (d : Bool) (v0 v1 v2 : Fin 3) (g0 g1 : Nat) : Prop :=
  s.dir = d ∧ g0 + g1 = k ∧
  v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧
  ¬ (v0.val = 0 ∧ v1.val = 1) ∧ ¬ (v0.val = 1 ∧ v1.val = 0) ∧
  (s.pos (shiftDir s.stone d 0)).val = v0.val ∧
  (s.pos (shiftDir s.stone d 1)).val = v1.val ∧
  (∀ i, 2 ≤ i → i < 2 + g0 → 3 ≤ (s.pos (shiftDir s.stone d i)).val) ∧
  (s.pos (shiftDir s.stone d (2 + g0))).val = v2.val ∧
  (∀ i, 3 + g0 ≤ i → i < 3 + k → 3 ≤ (s.pos (shiftDir s.stone d i)).val)

/-- Macro-step of `3 * g0 + 1` steps in `compl_{3+k}(K_3 - e)`: flips across `g0` universal
vertices and advances 1 window step, either hitting a `0-1` swap or landing in
`IsMacro3 s' d p v2 q k 0`. -/
private theorem macro_step_3 {k : Nat} (s : State (3 + k)) (d : Bool) (v0 v1 v2 : Fin 3) (g0 g1 : Nat)
    (hm3 : IsMacro3 s d v0 v1 v2 g0 g1) :
    let G := SimpleGraph.complN 3 (3 + k) (KmMinusE 3)
    let p := if g0 % 2 = 0 then v0 else v1
    let q := if g0 % 2 = 0 then v1 else v0
    let s' := stepIter G (3 * g0 + 1) s
    s'.dir = d ∧
    (s'.pos s'.stone).val = p.val ∧
    (s'.pos (shiftPos s'.stone d)).val = v2.val ∧
    (∀ t, t < 3 * g0 + 1 → ¬ IsZeroOneSwap (stepIter G t s)) ∧
    (¬ (p.val = 0 ∧ v2.val = 1) → ¬ (p.val = 1 ∧ v2.val = 0) → IsMacro3 s' d p v2 q k 0) := by
  intro G p q s'
  rcases hm3 with ⟨hdir, hsum, h01, h02, h12, hn01, hn10, hp0, hp1, hgap0, hp2, hgap1⟩
  let j := s.stone
  have hnonadj : G.adj (s.pos j) (s.pos (shiftDir j d 1)) = false := by
    have hne : s.pos j ≠ s.pos (shiftDir j d 1) := fun h =>
      shiftDir_ne_of_lt j d (by omega : 0 < 3 + k) (by omega : 1 < 3 + k) (by omega) (s.pos_inj h)
    rw [complN_KmMinusE_adj_false _ _ hne]
    rw [shiftDir_zero] at hp0
    have hv0 := v0.isLt; have hv1 := v1.isLt
    dsimp only [j]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hf := flip_gap_steps (m := 3) (n := 3 + k) (by omega) (by omega) s d hdir g0 (by omega)
    hnonadj (fun i h1 h2 => hgap0 i h1 (by omega))
  rcases (⟨stepIter G (3 * g0) s, rfl⟩ : ∃ sf, sf = stepIter G (3 * g0) s) with ⟨sf, hsf_def⟩
  have hsf_st : sf.stone = shiftDir j d g0 := by rw [hsf_def]; exact hf.1
  have hsf_dir : sf.dir = d := by rw [hsf_def]; exact hf.2.1
  have hsf_p : (sf.pos (shiftDir j d g0)).val = p.val := by
    rw [hsf_def, hf.2.2.1]; dsimp only [p]
    by_cases hev : g0 % 2 = 0
    · rw [if_pos hev, if_pos hev]; rw [shiftDir_zero] at hp0; exact hp0
    · rw [if_neg hev, if_neg hev]; exact hp1
  have hsf_q : (sf.pos (shiftDir j d (g0 + 1))).val = q.val := by
    rw [hsf_def, hf.2.2.2.1]; dsimp only [q]
    by_cases hev : g0 % 2 = 0
    · rw [if_pos hev, if_pos hev]; exact hp1
    · rw [if_neg hev, if_neg hev]; rw [shiftDir_zero] at hp0; exact hp0
  have hsf_u : ∀ i, i < g0 → 3 ≤ (sf.pos (shiftDir j d i)).val := by
    intro i hi; rw [hsf_def]; exact hf.2.2.2.2.1 i hi
  have hsf_other : ∀ i, g0 + 2 ≤ i → i < 3 + k → sf.pos (shiftDir j d i) = s.pos (shiftDir j d i) := by
    intro i h1 h2; rw [hsf_def]; exact hf.2.2.2.2.2.1 i h1 h2
  -- Next 1 step from `sf` is a window step swapping `p` (at `g0`) and `q` (at `g0 + 1`):
  have hne_pq : p ≠ q := by dsimp only [p, q]; by_cases hev : g0 % 2 = 0 <;> simp [hev, h01, Ne.symm h01]
  have hnot01_pq : ¬ (p.val = 0 ∧ q.val = 1) ∧ ¬ (p.val = 1 ∧ q.val = 0) := by
    dsimp only [p, q]; by_cases hev : g0 % 2 = 0
    · rw [if_pos hev, if_pos hev]; exact ⟨hn01, hn10⟩
    · rw [if_neg hev, if_neg hev]; exact ⟨fun ⟨h1, h2⟩ => hn10 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => hn01 ⟨h2, h1⟩⟩
  have hsf_nonadj : G.adj (sf.pos sf.stone) (sf.pos (shiftPos sf.stone sf.dir)) = false := by
    rw [hsf_st, hsf_dir, ← shiftDir_succ]
    have hne : sf.pos (shiftDir j d g0) ≠ sf.pos (shiftDir j d (g0 + 1)) := fun h =>
      shiftDir_ne_of_lt j d (by omega) (by omega) (by omega) (sf.pos_inj h)
    rw [complN_KmMinusE_adj_false _ _ hne]
    exact ⟨by have := p.isLt; omega, by have := q.isLt; omega,
      by omega, by omega⟩
  have hs'_eq : s' = refractStep G sf := by
    dsimp only [s']; rw [stepIter_add, ← hsf_def]; rfl
  have hs'_st : s'.stone = shiftDir j d (g0 + 1) := by
    rw [hs'_eq, refractStep_stone_of_false G sf hsf_nonadj, hsf_st, hsf_dir]; rfl
  have hs'_dir : s'.dir = d := by rw [hs'_eq, refractStep_dir_of_false G sf hsf_nonadj, hsf_dir]
  have hs'_pos_q : (s'.pos (shiftDir j d g0)).val = q.val := by
    rw [hs'_eq, refractStep_pos]; unfold State.swapAt; rw [hsf_st, hsf_dir, ← shiftDir_succ, if_pos rfl]
    exact hsf_q
  have hs'_pos_p : (s'.pos (shiftDir j d (g0 + 1))).val = p.val := by
    rw [hs'_eq, refractStep_pos]; unfold State.swapAt; rw [hsf_st, hsf_dir, ← shiftDir_succ]
    rw [if_neg (shiftDir_ne_of_lt j d (by omega) (by omega) (by omega)), if_pos rfl]; exact hsf_p
  have hs'_pos_other : ∀ i, i < 3 + k → i ≠ g0 → i ≠ g0 + 1 →
      s'.pos (shiftDir j d i) = sf.pos (shiftDir j d i) := by
    intro i hi h1 h2
    rw [hs'_eq, refractStep_pos]; unfold State.swapAt; rw [hsf_st, hsf_dir, ← shiftDir_succ]
    rw [if_neg (shiftDir_ne_of_lt j d hi (by omega) h1),
        if_neg (shiftDir_ne_of_lt j d hi (by omega) h2)]
  have hs'_pos_v2 : (s'.pos (shiftDir j d (g0 + 2))).val = v2.val := by
    rw [hs'_pos_other (g0 + 2) (by omega) (by omega) (by omega),
        hsf_other (g0 + 2) (by omega) (by omega), show g0 + 2 = 2 + g0 from by omega]
    exact hp2
  refine ⟨hs'_dir, by rw [hs'_st]; exact hs'_pos_p,
    by rw [hs'_st, ← shiftDir_succ]; exact hs'_pos_v2, ?_, ?_⟩
  · intro t ht
    by_cases htg : t < 3 * g0
    · exact hf.2.2.2.2.2.2 t htg
    · have hteq : t = 3 * g0 := by omega
      subst hteq; rw [← hsf_def]
      intro h01'; unfold IsZeroOneSwap at h01'
      rw [hsf_st, hsf_dir, ← shiftDir_succ, hsf_p, hsf_q] at h01'
      rcases h01' with h | h
      · exact hnot01_pq.1 h
      · exact hnot01_pq.2 h
  · intro hpv1 hpv2
    have hp_ne_v2 : p ≠ v2 := by dsimp only [p]; by_cases hev : g0 % 2 = 0 <;> simp [hev, h02, h12]
    have hq_ne_v2 : q ≠ v2 := by dsimp only [q]; by_cases hev : g0 % 2 = 0 <;> simp [hev, h02, h12]
    refine ⟨hs'_dir, by omega, hp_ne_v2, hne_pq, Ne.symm hq_ne_v2, hpv1, hpv2,
      by rw [shiftDir_zero, hs'_st]; exact hs'_pos_p,
      by rw [hs'_st, shiftDir_add]; exact hs'_pos_v2, ?_, ?_, fun i h1 h2 => absurd h1 (by omega)⟩
    · intro i hi2 hik
      rw [hs'_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < 3 + k)]
      by_cases hwrap : g0 + 1 + i < 3 + k
      · rw [Nat.mod_eq_of_lt hwrap, hs'_pos_other _ hwrap (by omega) (by omega),
            hsf_other _ (by omega) hwrap]
        exact hgap1 (g0 + 1 + i) (by omega) hwrap
      · have hmod : (g0 + 1 + i) % (3 + k) = g0 + 1 + i - (3 + k) := by
          have hadd : g0 + 1 + i = (3 + k) + (g0 + 1 + i - (3 + k)) := by omega
          conv => lhs; rw [hadd]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hs'_pos_other _ (by omega) (by omega) (by omega)]
        exact hsf_u _ (by omega)
    · rw [hs'_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < 3 + k)]
      have hmod : (g0 + 1 + (2 + k)) % (3 + k) = g0 := by
        have : g0 + 1 + (2 + k) = (3 + k) + g0 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; exact hs'_pos_q

/-- **Theorem 4 (Part 3 — `m = 3`, Odd Gaps)**:
For every `r : Nat`, `compl_{3 + (2r + 1)}(K_3 - e)` is ensnaring. -/
theorem compl_KmMinusE_3_odd_ensnaring (r : Nat) :
    IsEnsnaring (SimpleGraph.complN 3 (3 + (2 * r + 1)) (KmMinusE 3)) := by
  let k := 2 * r + 1
  let G := SimpleGraph.complN 3 (3 + k) (KmMinusE 3)
  have hk_odd : k % 2 = 1 := by dsimp [k]; omega
  -- Step 1: Every `IsZeroToOne s0` is contractible!
  have h01_con : ∀ s0 : State (3 + k), IsZeroToOne s0 → IsContractible G s0 := by
    intro s0 h0
    let j := s0.stone
    let d := s0.dir
    let d' := !d
    let s1 := refractStep G s0
    by_cases huniv : 3 ≤ (s1.pos (shiftPos j d')).val
    · exact zeroToOne_univ_next_contractible (m := 3) (n := 3 + k) (by omega) (by omega) s0 h0 huniv
    · have hadj0 : G.adj (s0.pos j) (s0.pos (shiftPos j d)) = true := by
        rw [complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s0.pos_inj h.symm))]
        exact Or.inr (Or.inr (Or.inl h0))
      have hs1_st : s1.stone = j := refractStep_stone_of_true G s0 hadj0
      have hs1_dir : s1.dir = d' := refractStep_dir_of_true G s0 hadj0
      have hs1_p0 : (s1.pos j).val = 1 := by
        change ((refractStep G s0).pos j).val = 1
        rw [refractStep_pos]; unfold State.swapAt; rw [if_pos rfl]; exact h0.2
      have hs1_pm : (s1.pos (shiftDir j d' (2 + k))).val = 0 := by
        have hpred : shiftDir j d' (2 + k) = shiftPos j d := by
          have h := shiftDir_pred (n := 3 + k) (by omega) j d'
          simp only [show 3 + k - 1 = 2 + k from by omega, d', Bool.not_not] at h; exact h
        rw [hpred]; change ((refractStep G s0).pos (shiftPos j d)).val = 0
        rw [refractStep_pos]; unfold State.swapAt
        rw [if_neg (shiftPos_ne_self (by omega) j d), if_pos rfl]; exact h0.1
      have hs1_p1 : (s1.pos (shiftDir j d' 1)).val = 2 := by
        have hne1 : (s1.pos (shiftDir j d' 1)).val ≠ 1 := fun h =>
          shiftDir_ne_of_lt j d' (by omega : 1 < 3 + k) (by omega : 0 < 3 + k) (by omega)
            (s1.pos_inj (Fin.ext (h.trans hs1_p0.symm)))
        have hne0 : (s1.pos (shiftDir j d' 1)).val ≠ 0 := fun h =>
          shiftDir_ne_of_lt j d' (by omega : 1 < 3 + k) (by omega : 2 + k < 3 + k) (by omega)
            (s1.pos_inj (Fin.ext (h.trans hs1_pm.symm)))
        change ¬ (3 ≤ (s1.pos (shiftDir j d' 1)).val) at huniv
        omega
      have hs1_m3 : IsMacro3 s1 d' ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ k 0 := by
        refine ⟨hs1_dir, by omega,
          by intro h; have := congrArg Fin.val h; dsimp at this; omega,
          by intro h; have := congrArg Fin.val h; dsimp at this; omega,
          by intro h; have := congrArg Fin.val h; dsimp at this; omega,
          by dsimp; omega, by dsimp; omega,
          by rw [shiftDir_zero, hs1_st]; exact hs1_p0,
          by rw [hs1_st]; exact hs1_p1, ?_,
          by rw [hs1_st]; exact hs1_pm, fun i h1 h2 => absurd h1 (by omega)⟩
        intro i h1 h2
        have hne0 : (s1.pos (shiftDir s1.stone d' i)).val ≠ 0 := fun h => by
          have h' : (s1.pos (shiftDir j d' i)).val = 0 := by rw [← hs1_st]; exact h
          exact shiftDir_ne_of_lt j d' (by omega : i < 3 + k) (by omega : 2 + k < 3 + k) (by omega)
            (s1.pos_inj (Fin.ext (h'.trans hs1_pm.symm)))
        have hne1 : (s1.pos (shiftDir s1.stone d' i)).val ≠ 1 := fun h => by
          have h' : (s1.pos (shiftDir j d' i)).val = 1 := by rw [← hs1_st]; exact h
          exact shiftDir_ne_of_lt j d' (by omega : i < 3 + k) (by omega : 0 < 3 + k) (by omega)
            (s1.pos_inj (Fin.ext (h'.trans hs1_p0.symm)))
        have hne2 : (s1.pos (shiftDir s1.stone d' i)).val ≠ 2 := fun h => by
          have h' : (s1.pos (shiftDir j d' i)).val = 2 := by rw [← hs1_st]; exact h
          exact shiftDir_ne_of_lt j d' (by omega : i < 3 + k) (by omega : 1 < 3 + k) (by omega)
            (s1.pos_inj (Fin.ext (h'.trans hs1_p1.symm)))
        omega
      -- 2 macro-steps from `s1` return to `0 → 1` in direction `d' = !s0.dir`!
      have hm1 := macro_step_3 s1 d' ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩ k 0 hs1_m3
      simp only [show k % 2 ≠ 0 from by omega, ↓reduceIte] at hm1
      rcases (⟨stepIter G (3 * k + 1) s1, rfl⟩ : ∃ s2, s2 = stepIter G (3 * k + 1) s1) with ⟨s2, hs2_def⟩
      have hs2_m3 : IsMacro3 s2 d' ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ k 0 := by
        rw [hs2_def]; exact hm1.2.2.2.2 (by omega) (by omega)
      have hm2 := macro_step_3 s2 d' ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ k 0 hs2_m3
      simp only [show k % 2 ≠ 0 from by omega, ↓reduceIte] at hm2
      let H := 1 + (3 * k + 1) + (3 * k + 1)
      have hH_eq : stepIter G H s0 = stepIter G (3 * k + 1) s2 := by
        dsimp only [H]
        rw [stepIter_add G (1 + (3 * k + 1)) (3 * k + 1), stepIter_add G 1 (3 * k + 1), hs2_def]; rfl
      have hret := zero_one_return_theorem (m := 3) (n := 3 + k) (by omega) (by omega) s0 H (by dsimp [H]; omega) h0
        (fun i h1 h2 => by
          have h1' : stepIter G i s0 = stepIter G (i - 1) s1 := by
            have : i = 1 + (i - 1) := by omega
            conv => lhs; rw [this, stepIter_add]
            rfl
          rw [h1']
          by_cases hc1 : i - 1 < 3 * k + 1
          · exact hm1.2.2.2.1 (i - 1) hc1
          · have hEq : stepIter G (i - 1) s1 = stepIter G (i - 1 - (3 * k + 1)) s2 := by
              rw [hs2_def, ← stepIter_add, show 3 * k + 1 + (i - 1 - (3 * k + 1)) = i - 1 from by omega]
            rw [hEq]; exact hm2.2.2.2.1 (i - 1 - (3 * k + 1)) (by dsimp [H] at h2; omega))
        (by rw [hH_eq]; exact ⟨hm2.2.1, by rw [hm2.1]; exact hm2.2.2.1⟩)
        (by rw [hH_eq]; exact hm2.1)
      exact hret.2.2
  -- Step 2: Every `IsZeroOneSwap` is contractible (via `swap01` if `1 → 0`):
  have hswap_con : ∀ s0 : State (3 + k), IsZeroOneSwap s0 → IsContractible G s0 := by
    intro s0 ht
    rcases ht with h01 | h10
    · exact h01_con s0 h01
    · let σ := swap01 (by omega : 2 ≤ 3 + k)
      have hinv := swap01_involution (by omega : 2 ≤ 3 + k)
      have hauto := swap01_adj (m := 3) (n := 3 + k) (by omega) (by omega)
      rw [← isContractible_applyInvolution (by omega) G σ hinv hauto]
      exact h01_con _ ⟨by dsimp only [applyInvolution, σ, swap01]; rw [if_neg (by rw [h10.1]; omega), if_pos h10.1],
        by dsimp only [applyInvolution, σ, swap01]; rw [if_pos h10.2]⟩
  -- Step 3: Every `IsMacro3` hits a `0-1` swap in ≤ 4 macro-steps!
  have hmacro_hits_odd : ∀ (s : State (3 + k)) (d : Bool) (a b c : Fin 3),
      IsMacro3 s d a b c k 0 → ∃ t, IsZeroOneSwap (stepIter G t s) := by
    intro s d a b c hm3
    have h1 := macro_step_3 s d a b c k 0 hm3
    simp only [show k % 2 ≠ 0 from by omega, ↓reduceIte] at h1
    by_cases hc1 : (b.val = 0 ∧ c.val = 1) ∨ (b.val = 1 ∧ c.val = 0)
    · exact ⟨3 * k + 1, by unfold IsZeroOneSwap; rw [h1.1, h1.2.1, h1.2.2.1]; exact hc1⟩
    · have hm3_2 : IsMacro3 (stepIter G (3 * k + 1) s) d b c a k 0 :=
        h1.2.2.2.2 (fun h => hc1 (Or.inl h)) (fun h => hc1 (Or.inr h))
      have h2 := macro_step_3 _ d b c a k 0 hm3_2
      simp only [show k % 2 ≠ 0 from by omega, ↓reduceIte] at h2
      by_cases hc2 : (c.val = 0 ∧ a.val = 1) ∨ (c.val = 1 ∧ a.val = 0)
      · exact ⟨(3 * k + 1) + (3 * k + 1), by
          rw [stepIter_add]; unfold IsZeroOneSwap; rw [h2.1, h2.2.1, h2.2.2.1]; exact hc2⟩
      · have hab : a ≠ b := hm3.2.2.1
        have hac : a ≠ c := hm3.2.2.2.1
        have hbc : b ≠ c := hm3.2.2.2.2.1
        have hn01 : ¬ (a.val = 0 ∧ b.val = 1) := hm3.2.2.2.2.2.1
        have hn10 : ¬ (a.val = 1 ∧ b.val = 0) := hm3.2.2.2.2.2.2.1
        have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
        have hne1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
        have hne2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
        have hne3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
        omega
  -- Step 4: Any state `s` either has a 6-cycle or hits a prerefractive state (`IsMacro3`)!
  intro s
  by_cases hall : ∀ t < 6, ¬ IsPrerefractive G (stepIter G t s)
  · have h6 := all_refract_six_cycle (by omega) G s hall
    rw [isContractible_iff_of_period (by omega) G ⟨by omega, h6.1⟩]
    exact h6.2.1
  · have hex : ∃ t < 6, IsPrerefractive G (stepIter G t s) :=
      Classical.byContradiction fun h => hall (fun t ht hp => h ⟨t, ht, hp⟩)
    rcases hex with ⟨t, _, hpre⟩
    rw [← isContractible_stepIter_iff (by omega) G s t]
    let st := stepIter G t s
    let d := st.dir
    have hne01 : st.pos st.stone ≠ st.pos (shiftPos st.stone d) := fun h =>
      shiftPos_ne_self (by omega) st.stone d (st.pos_inj h.symm)
    have hpre' := (complN_KmMinusE_adj_false _ _ hne01).mp hpre
    let v0 : Fin 3 := ⟨(st.pos st.stone).val, hpre'.1⟩
    let v1 : Fin 3 := ⟨(st.pos (shiftPos st.stone d)).val, hpre'.2.1⟩
    have hv01_val : v0.val ≠ v1.val := fun h => hne01 (Fin.ext h)
    have hv01 : v0 ≠ v1 := fun h => hv01_val (congrArg Fin.val h)
    let v2 : Fin 3 := ⟨3 - v0.val - v1.val, by have := v0.isLt; have := v1.isLt; omega⟩
    have hv02 : v0 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2] at this; have := v0.isLt; have := v1.isLt; omega
    have hv12 : v1 ≠ v2 := by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2] at this; have := v0.isLt; have := v1.isLt; omega
    rcases exists_shiftDir st.stone (st.inv ⟨v2.val, by omega⟩) d with ⟨i2, hi2_lt, hi2_eq⟩
    have hst_i2 : (st.pos (shiftDir st.stone d i2)).val = v2.val := by rw [hi2_eq, st.right_inv]
    have hi2_ge2 : 2 ≤ i2 := by
      have hne0 : i2 ≠ 0 := by intro h; subst h; rw [shiftDir_zero] at hst_i2; exact hv02 (Fin.ext hst_i2)
      have hne1 : i2 ≠ 1 := by intro h; subst h; rw [shiftDir_one] at hst_i2; exact hv12 (Fin.ext hst_i2)
      omega
    let g0 := i2 - 2
    let g1 := k - g0
    have hm3 : IsMacro3 st d v0 v1 v2 g0 g1 := by
      refine ⟨rfl, by omega, hv01, hv02, hv12, hpre'.2.2.1, hpre'.2.2.2, rfl, rfl, ?_,
        by rw [show 2 + g0 = i2 from by omega]; exact hst_i2, ?_⟩
      · intro i h1 h2
        have hn0 : (st.pos (shiftDir st.stone d i)).val ≠ v0.val := fun h =>
          shiftDir_ne_of_lt st.stone d (by omega) (by omega : 0 < 3 + k) (by omega) (st.pos_inj (Fin.ext h))
        have hn1 : (st.pos (shiftDir st.stone d i)).val ≠ v1.val := fun h =>
          shiftDir_ne_of_lt st.stone d (by omega) (by omega : 1 < 3 + k) (by omega) (st.pos_inj (Fin.ext h))
        have hn2 : (st.pos (shiftDir st.stone d i)).val ≠ v2.val := fun h =>
          shiftDir_ne_of_lt st.stone d (by omega) (by omega) (by omega) (st.pos_inj (Fin.ext (h.trans hst_i2.symm)))
        have := v0.isLt; have := v1.isLt; dsimp [v2] at hn2; omega
      · intro i h1 h2
        have hn0 : (st.pos (shiftDir st.stone d i)).val ≠ v0.val := fun h =>
          shiftDir_ne_of_lt st.stone d (by omega) (by omega : 0 < 3 + k) (by omega) (st.pos_inj (Fin.ext h))
        have hn1 : (st.pos (shiftDir st.stone d i)).val ≠ v1.val := fun h =>
          shiftDir_ne_of_lt st.stone d (by omega) (by omega : 1 < 3 + k) (by omega) (st.pos_inj (Fin.ext h))
        have hn2 : (st.pos (shiftDir st.stone d i)).val ≠ v2.val := fun h =>
          shiftDir_ne_of_lt st.stone d (by omega) (by omega) (by omega) (st.pos_inj (Fin.ext (h.trans hst_i2.symm)))
        have := v0.isLt; have := v1.isLt; dsimp [v2] at hn2; omega
    have hstep1 := macro_step_3 st d v0 v1 v2 g0 g1 hm3
    let p := if g0 % 2 = 0 then v0 else v1
    let q := if g0 % 2 = 0 then v1 else v0
    by_cases hhit1 : (p.val = 0 ∧ v2.val = 1) ∨ (p.val = 1 ∧ v2.val = 0)
    · rw [← isContractible_stepIter_iff (by omega) G st (3 * g0 + 1)]
      exact hswap_con _ (by unfold IsZeroOneSwap; rw [hstep1.1, hstep1.2.1, hstep1.2.2.1]; exact hhit1)
    · have hm3' := hstep1.2.2.2.2 (fun h => hhit1 (Or.inl h)) (fun h => hhit1 (Or.inr h))
      rcases hmacro_hits_odd _ d p v2 q hm3' with ⟨t2, ht2⟩
      rw [← isContractible_stepIter_iff (by omega) G st (3 * g0 + 1),
          ← isContractible_stepIter_iff (by omega) G _ t2]
      exact hswap_con _ ht2

/-- Prerefractive macro-state predicate for `compl_{4+k}(K_4 - e)`. -/
private def IsMacro4 {k : Nat} (s : State (4 + k)) (d : Bool) (v0 v1 v2 v3 : Fin 4)
    (g0 g1 g2 : Nat) : Prop :=
  s.dir = d ∧ g0 + g1 + g2 = k ∧
  v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
  ¬ (v0.val = 0 ∧ v1.val = 1) ∧ ¬ (v0.val = 1 ∧ v1.val = 0) ∧
  (s.pos (shiftDir s.stone d 0)).val = v0.val ∧
  (s.pos (shiftDir s.stone d 1)).val = v1.val ∧
  (∀ i, 2 ≤ i → i < 2 + g0 → 4 ≤ (s.pos (shiftDir s.stone d i)).val) ∧
  (s.pos (shiftDir s.stone d (2 + g0))).val = v2.val ∧
  (∀ i, 3 + g0 ≤ i → i < 3 + g0 + g1 → 4 ≤ (s.pos (shiftDir s.stone d i)).val) ∧
  (s.pos (shiftDir s.stone d (3 + g0 + g1))).val = v3.val ∧
  (∀ i, 4 + g0 + g1 ≤ i → i < 4 + k → 4 ≤ (s.pos (shiftDir s.stone d i)).val)

/-- Macro-step of `3 * g0 + 1` steps in `compl_{4+k}(K_4 - e)`: flips across `g0` universal
vertices and advances 1 window step, either hitting a `0-1` swap or landing in
`IsMacro4 s' d p v2 v3 q g1 (g2 + g0) 0`. -/
private theorem macro_step_4 {k : Nat} (s : State (4 + k)) (d : Bool) (v0 v1 v2 v3 : Fin 4)
    (g0 g1 g2 : Nat) (hm4 : IsMacro4 s d v0 v1 v2 v3 g0 g1 g2) :
    let G := SimpleGraph.complN 4 (4 + k) (KmMinusE 4)
    let p := if g0 % 2 = 0 then v0 else v1
    let q := if g0 % 2 = 0 then v1 else v0
    let s' := stepIter G (3 * g0 + 1) s
    s'.dir = d ∧
    (s'.pos s'.stone).val = p.val ∧
    (s'.pos (shiftPos s'.stone d)).val = v2.val ∧
    (∀ t, t < 3 * g0 + 1 → ¬ IsZeroOneSwap (stepIter G t s)) ∧
    (¬ (p.val = 0 ∧ v2.val = 1) → ¬ (p.val = 1 ∧ v2.val = 0) →
      IsMacro4 s' d p v2 v3 q g1 (g2 + g0) 0) := by
  intro G p q s'
  rcases hm4 with ⟨hdir, hsum, h01, h02, h03, h12, h13, h23, hn01, hn10,
    hp0, hp1, hgap0, hp2, hgap1, hp3, hgap2⟩
  let j := s.stone
  have hnonadj : G.adj (s.pos j) (s.pos (shiftDir j d 1)) = false := by
    have hne : s.pos j ≠ s.pos (shiftDir j d 1) := fun h =>
      shiftDir_ne_of_lt j d (by omega : 0 < 4 + k) (by omega : 1 < 4 + k) (by omega) (s.pos_inj h)
    rw [complN_KmMinusE_adj_false _ _ hne]
    rw [shiftDir_zero] at hp0
    have hv0 := v0.isLt; have hv1 := v1.isLt
    dsimp only [j]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hf := flip_gap_steps (m := 4) (n := 4 + k) (by omega) (by omega) s d hdir g0 (by omega)
    hnonadj (fun i h1 h2 => hgap0 i h1 (by omega))
  rcases (⟨stepIter G (3 * g0) s, rfl⟩ : ∃ sf, sf = stepIter G (3 * g0) s) with ⟨sf, hsf_def⟩
  have hsf_st : sf.stone = shiftDir j d g0 := by rw [hsf_def]; exact hf.1
  have hsf_dir : sf.dir = d := by rw [hsf_def]; exact hf.2.1
  have hsf_p : (sf.pos (shiftDir j d g0)).val = p.val := by
    rw [hsf_def, hf.2.2.1]; dsimp only [p]
    by_cases hev : g0 % 2 = 0
    · rw [if_pos hev, if_pos hev]; rw [shiftDir_zero] at hp0; exact hp0
    · rw [if_neg hev, if_neg hev]; exact hp1
  have hsf_q : (sf.pos (shiftDir j d (g0 + 1))).val = q.val := by
    rw [hsf_def, hf.2.2.2.1]; dsimp only [q]
    by_cases hev : g0 % 2 = 0
    · rw [if_pos hev, if_pos hev]; exact hp1
    · rw [if_neg hev, if_neg hev]; rw [shiftDir_zero] at hp0; exact hp0
  have hsf_u : ∀ i, i < g0 → 4 ≤ (sf.pos (shiftDir j d i)).val := by
    intro i hi; rw [hsf_def]; exact hf.2.2.2.2.1 i hi
  have hsf_other : ∀ i, g0 + 2 ≤ i → i < 4 + k → sf.pos (shiftDir j d i) = s.pos (shiftDir j d i) := by
    intro i h1 h2; rw [hsf_def]; exact hf.2.2.2.2.2.1 i h1 h2
  have hne_pq : p ≠ q := by dsimp only [p, q]; by_cases hev : g0 % 2 = 0 <;> simp [hev, h01, Ne.symm h01]
  have hnot01_pq : ¬ (p.val = 0 ∧ q.val = 1) ∧ ¬ (p.val = 1 ∧ q.val = 0) := by
    dsimp only [p, q]; by_cases hev : g0 % 2 = 0
    · rw [if_pos hev, if_pos hev]; exact ⟨hn01, hn10⟩
    · rw [if_neg hev, if_neg hev]; exact ⟨fun ⟨h1, h2⟩ => hn10 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => hn01 ⟨h2, h1⟩⟩
  have hsf_nonadj : G.adj (sf.pos sf.stone) (sf.pos (shiftPos sf.stone sf.dir)) = false := by
    rw [hsf_st, hsf_dir, ← shiftDir_succ]
    have hne : sf.pos (shiftDir j d g0) ≠ sf.pos (shiftDir j d (g0 + 1)) := fun h =>
      shiftDir_ne_of_lt j d (by omega) (by omega) (by omega) (sf.pos_inj h)
    rw [complN_KmMinusE_adj_false _ _ hne]
    exact ⟨by have := p.isLt; omega, by have := q.isLt; omega, by omega, by omega⟩
  have hs'_eq : s' = refractStep G sf := by
    dsimp only [s']; rw [stepIter_add, ← hsf_def]; rfl
  have hs'_st : s'.stone = shiftDir j d (g0 + 1) := by
    rw [hs'_eq, refractStep_stone_of_false G sf hsf_nonadj, hsf_st, hsf_dir]; rfl
  have hs'_dir : s'.dir = d := by rw [hs'_eq, refractStep_dir_of_false G sf hsf_nonadj, hsf_dir]
  have hs'_pos_q : (s'.pos (shiftDir j d g0)).val = q.val := by
    rw [hs'_eq, refractStep_pos]; unfold State.swapAt; rw [hsf_st, hsf_dir, ← shiftDir_succ, if_pos rfl]
    exact hsf_q
  have hs'_pos_p : (s'.pos (shiftDir j d (g0 + 1))).val = p.val := by
    rw [hs'_eq, refractStep_pos]; unfold State.swapAt; rw [hsf_st, hsf_dir, ← shiftDir_succ]
    rw [if_neg (shiftDir_ne_of_lt j d (by omega) (by omega) (by omega)), if_pos rfl]; exact hsf_p
  have hs'_pos_other : ∀ i, i < 4 + k → i ≠ g0 → i ≠ g0 + 1 →
      s'.pos (shiftDir j d i) = sf.pos (shiftDir j d i) := by
    intro i hi h1 h2
    rw [hs'_eq, refractStep_pos]; unfold State.swapAt; rw [hsf_st, hsf_dir, ← shiftDir_succ]
    rw [if_neg (shiftDir_ne_of_lt j d hi (by omega) h1),
        if_neg (shiftDir_ne_of_lt j d hi (by omega) h2)]
  have hs'_pos_v2 : (s'.pos (shiftDir j d (g0 + 2))).val = v2.val := by
    rw [hs'_pos_other (g0 + 2) (by omega) (by omega) (by omega),
        hsf_other (g0 + 2) (by omega) (by omega), show g0 + 2 = 2 + g0 from by omega]
    exact hp2
  refine ⟨hs'_dir, by rw [hs'_st]; exact hs'_pos_p,
    by rw [hs'_st, ← shiftDir_succ]; exact hs'_pos_v2, ?_, ?_⟩
  · intro t ht
    by_cases htg : t < 3 * g0
    · exact hf.2.2.2.2.2.2 t htg
    · have hteq : t = 3 * g0 := by omega
      subst hteq; rw [← hsf_def]
      intro h01'; unfold IsZeroOneSwap at h01'
      rw [hsf_st, hsf_dir, ← shiftDir_succ, hsf_p, hsf_q] at h01'
      rcases h01' with h | h
      · exact hnot01_pq.1 h
      · exact hnot01_pq.2 h
  · intro hpv1 hpv2
    have hp2' : p ≠ v2 := by dsimp only [p]; by_cases hev : g0 % 2 = 0 <;> simp [hev, h02, h12]
    have hp3' : p ≠ v3 := by dsimp only [p]; by_cases hev : g0 % 2 = 0 <;> simp [hev, h03, h13]
    have hq2' : v2 ≠ q := by dsimp only [q]; by_cases hev : g0 % 2 = 0 <;> simp [hev, Ne.symm h02, Ne.symm h12]
    have hq3' : v3 ≠ q := by dsimp only [q]; by_cases hev : g0 % 2 = 0 <;> simp [hev, Ne.symm h03, Ne.symm h13]
    refine ⟨hs'_dir, by omega, hp2', hp3', hne_pq, h23, hq2', hq3', hpv1, hpv2,
      by rw [shiftDir_zero, hs'_st]; exact hs'_pos_p,
      by rw [hs'_st, shiftDir_add]; exact hs'_pos_v2, ?_, ?_, ?_, ?_,
      fun i h1 h2 => absurd h1 (by omega)⟩
    · intro i h1 h2
      rw [hs'_st, shiftDir_add, hs'_pos_other _ (by omega) (by omega) (by omega),
          hsf_other _ (by omega) (by omega)]
      exact hgap1 _ (by omega) (by omega)
    · rw [hs'_st, shiftDir_add, hs'_pos_other _ (by omega) (by omega) (by omega),
          hsf_other _ (by omega) (by omega), show g0 + 1 + (2 + g1) = 3 + g0 + g1 from by omega]
      exact hp3
    · intro i h1 h2
      rw [hs'_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < 4 + k)]
      by_cases hwrap : g0 + 1 + i < 4 + k
      · rw [Nat.mod_eq_of_lt hwrap, hs'_pos_other _ hwrap (by omega) (by omega),
            hsf_other _ (by omega) hwrap]
        exact hgap2 (g0 + 1 + i) (by omega) hwrap
      · have hmod : (g0 + 1 + i) % (4 + k) = g0 + 1 + i - (4 + k) := by
          have hadd : g0 + 1 + i = (4 + k) + (g0 + 1 + i - (4 + k)) := by omega
          conv => lhs; rw [hadd]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, hs'_pos_other _ (by omega) (by omega) (by omega)]
        exact hsf_u _ (by omega)
    · rw [hs'_st, shiftDir_add, ← shiftDir_mod (by omega : 0 < 4 + k)]
      have hmod : (g0 + 1 + (3 + g1 + (g2 + g0))) % (4 + k) = g0 := by
        have : g0 + 1 + (3 + g1 + (g2 + g0)) = (4 + k) + g0 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; exact hs'_pos_q

/-- Finite parity transition table for `compl_{4+k}(K_4 - e)` (`k` odd):
pure kernel `decide` verifies that all 80 valid odd-parity macro-states hit a `0-1` swap in ≤ 7 steps. -/
private def step4Par (v0 v1 v2 v3 : Fin 4) (b0 b1 b2 : Bool) :
    Option (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool) :=
  let p := if b0 then v1 else v0
  let q := if b0 then v0 else v1
  if (p.val == 0 && v2.val == 1) || (p.val == 1 && v2.val == 0) then none
  else some (p, v2, v3, q, b1, xor b2 b0, false)

private def hits4Par : Nat → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool → Bool → Bool → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, v0, v1, v2, v3, b0, b1, b2 =>
    match step4Par v0 v1 v2 v3 b0 b1 b2 with
    | none => true
    | some (v0', v1', v2', v3', b0', b1', b2') => hits4Par fuel v0' v1' v2' v3' b0' b1' b2'

private theorem hits4Par_all :
    ∀ v0 v1 v2 v3 : Fin 4, ∀ b0 b1 b2 : Bool,
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
      ¬ (v0.val = 0 ∧ v1.val = 1) → ¬ (v0.val = 1 ∧ v1.val = 0) →
      xor (xor b0 b1) b2 = true →
      hits4Par 7 v0 v1 v2 v3 b0 b1 b2 = true := by decide

/-- Helper: `hits4Par fuel` soundness — any `IsMacro4` state whose parity abstraction hits in `fuel`
steps reaches a `0-1` swap. -/
private theorem hits4Par_sound {k : Nat} :
    ∀ (fuel : Nat) (s : State (4 + k)) (d : Bool) (v0 v1 v2 v3 : Fin 4) (g0 g1 g2 : Nat),
      IsMacro4 s d v0 v1 v2 v3 g0 g1 g2 →
      hits4Par fuel v0 v1 v2 v3 (decide (g0 % 2 = 1)) (decide (g1 % 2 = 1)) (decide (g2 % 2 = 1)) = true →
      ∃ t, IsZeroOneSwap (stepIter (SimpleGraph.complN 4 (4 + k) (KmMinusE 4)) t s) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [hits4Par] at h
  | succ fuel ih =>
    intro s d v0 v1 v2 v3 g0 g1 g2 hm4 hhits
    have hm := macro_step_4 s d v0 v1 v2 v3 g0 g1 g2 hm4
    let p := if g0 % 2 = 0 then v0 else v1
    let q := if g0 % 2 = 0 then v1 else v0
    have hp_eq : (if decide (g0 % 2 = 1) then v1 else v0) = p := by
      dsimp only [p]; by_cases h : g0 % 2 = 0
      · simp [h]
      · have h1 : g0 % 2 = 1 := by omega
        simp [h1]
    have hq_eq : (if decide (g0 % 2 = 1) then v0 else v1) = q := by
      dsimp only [q]; by_cases h : g0 % 2 = 0
      · simp [h]
      · have h1 : g0 % 2 = 1 := by omega
        simp [h1]
    by_cases hhit : (p.val = 0 ∧ v2.val = 1) ∨ (p.val = 1 ∧ v2.val = 0)
    · exact ⟨3 * g0 + 1, by unfold IsZeroOneSwap; rw [hm.1, hm.2.1, hm.2.2.1]; exact hhit⟩
    · have hcond : ((p.val == 0 && v2.val == 1) || (p.val == 1 && v2.val == 0)) = false := by
        cases hc : ((p.val == 0 && v2.val == 1) || (p.val == 1 && v2.val == 0))
        · rfl
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          exact absurd hc hhit
      have hstep_eq : step4Par v0 v1 v2 v3 (decide (g0 % 2 = 1)) (decide (g1 % 2 = 1)) (decide (g2 % 2 = 1)) =
          some (p, v2, v3, q, decide (g1 % 2 = 1), decide ((g2 + g0) % 2 = 1), false) := by
        unfold step4Par
        rw [hp_eq, hq_eq]; dsimp only; rw [hcond]
        have hxor : xor (decide (g2 % 2 = 1)) (decide (g0 % 2 = 1)) = decide ((g2 + g0) % 2 = 1) := by
          by_cases h2 : g2 % 2 = 1 <;> by_cases h0 : g0 % 2 = 1 <;> simp [h2, h0] <;> omega
        rw [hxor]; rfl
      simp only [hits4Par, hstep_eq] at hhits
      have hm4' := hm.2.2.2.2 (fun h => hhit (Or.inl h)) (fun h => hhit (Or.inr h))
      rcases ih _ d p v2 v3 q g1 (g2 + g0) 0 hm4' hhits with ⟨t', ht'⟩
      exact ⟨(3 * g0 + 1) + t', by rw [stepIter_add]; exact ht'⟩

private theorem fin4_exists_two_others :
    ∀ v0 v1 : Fin 4, v0 ≠ v1 → ∃ a b : Fin 4, v0 ≠ a ∧ v0 ≠ b ∧ v1 ≠ a ∧ v1 ≠ b ∧ a ≠ b := by
  decide

private theorem fin4_exhaustive :
    ∀ v0 v1 v2 v3 : Fin 4,
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
      ∀ x : Fin 4, x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 := by
  decide

/-- **Theorem 4 (Part 4 — `m = 4`, Odd Gaps)**:
For every `r : Nat`, `compl_{4 + (2r + 1)}(K_4 - e)` is ensnaring. -/
theorem compl_KmMinusE_4_odd_ensnaring (r : Nat) :
    IsEnsnaring (SimpleGraph.complN 4 (4 + (2 * r + 1)) (KmMinusE 4)) := by
  let k := 2 * r + 1
  let G := SimpleGraph.complN 4 (4 + k) (KmMinusE 4)
  -- Helper: from `IsMacro4 s d 1 u1 u2 0 g0 g1 0` with `g0 + g1 = k` odd, reach `IsZeroToOne` in
  -- 3 macro-steps (`g0` odd) or 7 macro-steps (`g0` even), with NO intermediate `0-1` swaps!
  have htrace_01 : ∀ (s1 : State (4 + k)) (d' : Bool) (u1 u2 : Fin 4) (g0 g1 : Nat),
      IsMacro4 s1 d' ⟨1, by omega⟩ u1 u2 ⟨0, by omega⟩ g0 g1 0 →
      ∃ T : Nat, 1 ≤ T ∧
        (∀ t, t < T → ¬ IsZeroOneSwap (stepIter G t s1)) ∧
        IsZeroToOne (stepIter G T s1) ∧ (stepIter G T s1).dir = d' := by
    intro s1 d' u1 u2 g0 g1 hm0
    have hsum : g0 + g1 = k := by have := hm0.2.1; omega
    have hu1_ge2 : 2 ≤ u1.val := by
      rcases hm0 with ⟨_, _, h1u1, _, _, _, hu10, _, _, _, _, _, _, _, _, _, _⟩
      have hne1 : u1.val ≠ 1 := fun h => h1u1 (Fin.ext h.symm)
      have hne0 : u1.val ≠ 0 := fun h => hu10 (Fin.ext h)
      omega
    have hu2_ge2 : 2 ≤ u2.val := by
      rcases hm0 with ⟨_, _, _, h1u2, _, _, _, hu20, _, _, _, _, _, _, _, _, _⟩
      have hne1 : u2.val ≠ 1 := fun h => h1u2 (Fin.ext h.symm)
      have hne0 : u2.val ≠ 0 := fun h => hu20 (Fin.ext h)
      omega
    by_cases hg0_odd : g0 % 2 = 1
    · -- 3 macro-steps: `(g0 odd, g1 even, 0)`!
      have hg0_ne : g0 % 2 ≠ 0 := by omega
      have hg1_ev : g1 % 2 = 0 := by omega
      have m1 := macro_step_4 s1 d' ⟨1, by omega⟩ u1 u2 ⟨0, by omega⟩ g0 g1 0 hm0
      simp only [hg0_ne, ↓reduceIte] at m1
      rcases (⟨stepIter G (3 * g0 + 1) s1, rfl⟩ : ∃ a1, a1 = stepIter G (3 * g0 + 1) s1) with ⟨a1, ha1⟩
      have hm1 : IsMacro4 a1 d' u1 u2 ⟨0, by omega⟩ ⟨1, by omega⟩ g1 (0 + g0) 0 := by
        rw [ha1]; exact m1.2.2.2.2 (by omega) (by omega)
      have m2 := macro_step_4 a1 d' u1 u2 ⟨0, by omega⟩ ⟨1, by omega⟩ g1 (0 + g0) 0 hm1
      simp only [hg1_ev, ↓reduceIte] at m2
      rcases (⟨stepIter G (3 * g1 + 1) a1, rfl⟩ : ∃ a2, a2 = stepIter G (3 * g1 + 1) a1) with ⟨a2, ha2⟩
      have hm2 : IsMacro4 a2 d' u1 ⟨0, by omega⟩ ⟨1, by omega⟩ u2 (0 + g0) (0 + g1) 0 := by
        rw [ha2]; exact m2.2.2.2.2 (by omega) (by omega)
      have m3 := macro_step_4 a2 d' u1 ⟨0, by omega⟩ ⟨1, by omega⟩ u2 (0 + g0) (0 + g1) 0 hm2
      simp only [Nat.zero_add, hg0_ne, ↓reduceIte] at m3
      let T1 := 3 * g0 + 1
      let T2 := 3 * g1 + 1
      let T3 := 3 * g0 + 1
      have hT_eq : stepIter G (T1 + T2 + T3) s1 = stepIter G T3 a2 := by
        rw [stepIter_add G (T1 + T2) T3, stepIter_add G T1 T2, ← ha1, ← ha2]
      refine ⟨T1 + T2 + T3, by dsimp [T1, T2, T3]; omega, ?_, ?_, ?_⟩
      · intro t ht
        by_cases h1 : t < T1
        · exact m1.2.2.2.1 t h1
        · by_cases h2 : t < T1 + T2
          · rw [show stepIter G t s1 = stepIter G (t - T1) a1 from by
              rw [ha1, ← stepIter_add, show T1 + (t - T1) = t from by omega]]
            exact m2.2.2.2.1 (t - T1) (by omega)
          · rw [show stepIter G t s1 = stepIter G (t - (T1 + T2)) a2 from by
              rw [ha2, ha1, ← stepIter_add, ← stepIter_add,
                  show T1 + (T2 + (t - (T1 + T2))) = t from by omega]]
            exact m3.2.2.2.1 (t - (T1 + T2)) (by omega)
      · rw [hT_eq]; exact ⟨m3.2.1, by rw [m3.1]; exact m3.2.2.1⟩
      · rw [hT_eq]; exact m3.1
    · -- 7 macro-steps: `(g0 even, g1 odd, 0)`!
      have hg0_ev : g0 % 2 = 0 := by omega
      have hg1_ne : g1 % 2 ≠ 0 := by omega
      have m1 := macro_step_4 s1 d' ⟨1, by omega⟩ u1 u2 ⟨0, by omega⟩ g0 g1 0 hm0
      simp only [hg0_ev, ↓reduceIte] at m1
      rcases (⟨stepIter G (3 * g0 + 1) s1, rfl⟩ : ∃ a1, a1 = stepIter G (3 * g0 + 1) s1) with ⟨a1, ha1⟩
      have hm1 : IsMacro4 a1 d' ⟨1, by omega⟩ u2 ⟨0, by omega⟩ u1 g1 g0 0 := by
        rw [ha1]; simpa [Nat.zero_add] using m1.2.2.2.2 (by omega) (by omega)
      have m2 := macro_step_4 a1 d' ⟨1, by omega⟩ u2 ⟨0, by omega⟩ u1 g1 g0 0 hm1
      simp only [hg1_ne, ↓reduceIte] at m2
      rcases (⟨stepIter G (3 * g1 + 1) a1, rfl⟩ : ∃ a2, a2 = stepIter G (3 * g1 + 1) a1) with ⟨a2, ha2⟩
      have hm2 : IsMacro4 a2 d' u2 ⟨0, by omega⟩ u1 ⟨1, by omega⟩ g0 g1 0 := by
        rw [ha2]; simpa [Nat.zero_add] using m2.2.2.2.2 (by omega) (by omega)
      have m3 := macro_step_4 a2 d' u2 ⟨0, by omega⟩ u1 ⟨1, by omega⟩ g0 g1 0 hm2
      simp only [hg0_ev, ↓reduceIte] at m3
      rcases (⟨stepIter G (3 * g0 + 1) a2, rfl⟩ : ∃ a3, a3 = stepIter G (3 * g0 + 1) a2) with ⟨a3, ha3⟩
      have hm3 : IsMacro4 a3 d' u2 u1 ⟨1, by omega⟩ ⟨0, by omega⟩ g1 g0 0 := by
        rw [ha3]; simpa [Nat.zero_add] using m3.2.2.2.2 (by omega) (by omega)
      have m4 := macro_step_4 a3 d' u2 u1 ⟨1, by omega⟩ ⟨0, by omega⟩ g1 g0 0 hm3
      simp only [hg1_ne, ↓reduceIte] at m4
      rcases (⟨stepIter G (3 * g1 + 1) a3, rfl⟩ : ∃ a4, a4 = stepIter G (3 * g1 + 1) a3) with ⟨a4, ha4⟩
      have hm4 : IsMacro4 a4 d' u1 ⟨1, by omega⟩ ⟨0, by omega⟩ u2 g0 g1 0 := by
        rw [ha4]; simpa [Nat.zero_add] using m4.2.2.2.2 (by omega) (by omega)
      have m5 := macro_step_4 a4 d' u1 ⟨1, by omega⟩ ⟨0, by omega⟩ u2 g0 g1 0 hm4
      simp only [hg0_ev, ↓reduceIte] at m5
      rcases (⟨stepIter G (3 * g0 + 1) a4, rfl⟩ : ∃ a5, a5 = stepIter G (3 * g0 + 1) a4) with ⟨a5, ha5⟩
      have hm5 : IsMacro4 a5 d' u1 ⟨0, by omega⟩ u2 ⟨1, by omega⟩ g1 g0 0 := by
        rw [ha5]; simpa [Nat.zero_add] using m5.2.2.2.2 (by omega) (by omega)
      have m6 := macro_step_4 a5 d' u1 ⟨0, by omega⟩ u2 ⟨1, by omega⟩ g1 g0 0 hm5
      simp only [hg1_ne, ↓reduceIte] at m6
      rcases (⟨stepIter G (3 * g1 + 1) a5, rfl⟩ : ∃ a6, a6 = stepIter G (3 * g1 + 1) a5) with ⟨a6, ha6⟩
      have hm6 : IsMacro4 a6 d' ⟨0, by omega⟩ u2 ⟨1, by omega⟩ u1 g0 g1 0 := by
        rw [ha6]; simpa [Nat.zero_add] using m6.2.2.2.2 (by omega) (by omega)
      have m7 := macro_step_4 a6 d' ⟨0, by omega⟩ u2 ⟨1, by omega⟩ u1 g0 g1 0 hm6
      simp only [hg0_ev, ↓reduceIte] at m7
      let A := 3 * g0 + 1
      let B := 3 * g1 + 1
      have hT_eq : stepIter G (A + B + A + B + A + B + A) s1 = stepIter G A a6 := by
        rw [stepIter_add G (A + B + A + B + A + B) A,
            stepIter_add G (A + B + A + B + A) B,
            stepIter_add G (A + B + A + B) A,
            stepIter_add G (A + B + A) B,
            stepIter_add G (A + B) A,
            stepIter_add G A B,
            ← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6]
      refine ⟨A + B + A + B + A + B + A, by dsimp [A, B]; omega, ?_, ?_, ?_⟩
      · intro t ht
        by_cases h1 : t < A
        · exact m1.2.2.2.1 t h1
        by_cases h2 : t < A + B
        · rw [show stepIter G t s1 = stepIter G (t - A) a1 from by
            rw [ha1, ← stepIter_add, show A + (t - A) = t from by omega]]
          exact m2.2.2.2.1 _ (by omega)
        by_cases h3 : t < A + B + A
        · rw [show stepIter G t s1 = stepIter G (t - (A + B)) a2 from by
            rw [ha2, ha1, ← stepIter_add, ← stepIter_add, show A + (B + (t - (A + B))) = t from by omega]]
          exact m3.2.2.2.1 _ (by omega)
        by_cases h4 : t < A + B + A + B
        · rw [show stepIter G t s1 = stepIter G (t - (A + B + A)) a3 from by
            rw [ha3, ha2, ha1, ← stepIter_add, ← stepIter_add, ← stepIter_add,
                show A + (B + (A + (t - (A + B + A)))) = t from by omega]]
          exact m4.2.2.2.1 _ (by omega)
        by_cases h5 : t < A + B + A + B + A
        · rw [show stepIter G t s1 = stepIter G (t - (A + B + A + B)) a4 from by
            rw [ha4, ha3, ha2, ha1, ← stepIter_add, ← stepIter_add, ← stepIter_add, ← stepIter_add,
                show A + (B + (A + (B + (t - (A + B + A + B))))) = t from by omega]]
          exact m5.2.2.2.1 _ (by omega)
        by_cases h6 : t < A + B + A + B + A + B
        · rw [show stepIter G t s1 = stepIter G (t - (A + B + A + B + A)) a5 from by
            rw [ha5, ha4, ha3, ha2, ha1, ← stepIter_add, ← stepIter_add, ← stepIter_add,
                ← stepIter_add, ← stepIter_add,
                show A + (B + (A + (B + (A + (t - (A + B + A + B + A)))))) = t from by omega]]
          exact m6.2.2.2.1 _ (by omega)
        · rw [show stepIter G t s1 = stepIter G (t - (A + B + A + B + A + B)) a6 from by
            rw [ha6, ha5, ha4, ha3, ha2, ha1, ← stepIter_add, ← stepIter_add, ← stepIter_add,
                ← stepIter_add, ← stepIter_add, ← stepIter_add,
                show A + (B + (A + (B + (A + (B + (t - (A + B + A + B + A + B))))))) = t from by omega]]
          exact m7.2.2.2.1 _ (by omega)
      · rw [hT_eq]; exact ⟨m7.2.1, by rw [m7.1]; exact m7.2.2.1⟩
      · rw [hT_eq]; exact m7.1
  -- Step 1: Every `IsZeroToOne s0` is contractible!
  have h01_con : ∀ s0 : State (4 + k), IsZeroToOne s0 → IsContractible G s0 := by
    intro s0 h0
    let j := s0.stone
    let d := s0.dir
    let d' := !d
    let s1 := refractStep G s0
    by_cases huniv : 4 ≤ (s1.pos (shiftPos j d')).val
    · exact zeroToOne_univ_next_contractible (m := 4) (n := 4 + k) (by omega) (by omega) s0 h0 huniv
    · have hadj0 : G.adj (s0.pos j) (s0.pos (shiftPos j d)) = true := by
        rw [complN_KmMinusE_adj _ _ (fun h => shiftPos_ne_self (by omega) j d (s0.pos_inj h.symm))]
        exact Or.inr (Or.inr (Or.inl h0))
      have hs1_st : s1.stone = j := refractStep_stone_of_true G s0 hadj0
      have hs1_dir : s1.dir = d' := refractStep_dir_of_true G s0 hadj0
      have hs1_p0 : (s1.pos j).val = 1 := by
        change ((refractStep G s0).pos j).val = 1
        rw [refractStep_pos]; unfold State.swapAt; rw [if_pos rfl]; exact h0.2
      have hs1_pm : (s1.pos (shiftDir j d' (3 + k))).val = 0 := by
        have hpred : shiftDir j d' (3 + k) = shiftPos j d := by
          have h := shiftDir_pred (n := 4 + k) (by omega) j d'
          simp only [show 4 + k - 1 = 3 + k from by omega, d', Bool.not_not] at h; exact h
        rw [hpred]; change ((refractStep G s0).pos (shiftPos j d)).val = 0
        rw [refractStep_pos]; unfold State.swapAt
        rw [if_neg (shiftPos_ne_self (by omega) j d), if_pos rfl]; exact h0.1
      let u1 : Fin 4 := ⟨(s1.pos (shiftPos j d')).val, by omega⟩
      have hu1_ne1 : u1 ≠ ⟨1, by omega⟩ := fun h =>
        shiftDir_ne_of_lt j d' (by omega : 1 < 4 + k) (by omega : 0 < 4 + k) (by omega)
          (s1.pos_inj (Fin.ext ((congrArg Fin.val h).trans hs1_p0.symm)))
      have hu1_ne0 : u1 ≠ ⟨0, by omega⟩ := fun h =>
        shiftDir_ne_of_lt j d' (by omega : 1 < 4 + k) (by omega : 3 + k < 4 + k) (by omega)
          (s1.pos_inj (Fin.ext ((congrArg Fin.val h).trans hs1_pm.symm)))
      let u2 : Fin 4 := ⟨5 - u1.val, by have := u1.isLt; have : u1.val ≠ 0 := fun h => hu1_ne0 (Fin.ext h); have : u1.val ≠ 1 := fun h => hu1_ne1 (Fin.ext h); omega⟩
      have hu1_ge2 : 2 ≤ u1.val := by
        have : u1.val ≠ 0 := fun h => hu1_ne0 (Fin.ext h)
        have : u1.val ≠ 1 := fun h => hu1_ne1 (Fin.ext h); omega
      have hu2_ne0 : u2 ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp [u2] at this; have := u1.isLt; omega
      have hu2_ne1 : u2 ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp [u2] at this; have := u1.isLt; omega
      have hu1_ne_u2 : u1 ≠ u2 := by intro h; have := congrArg Fin.val h; dsimp [u2] at this; omega
      rcases exists_shiftDir j (s1.inv ⟨u2.val, by omega⟩) d' with ⟨i2, hi2_lt, hi2_eq⟩
      have hs1_u2 : (s1.pos (shiftDir j d' i2)).val = u2.val := by rw [hi2_eq, s1.right_inv]
      have hi2_bounds : 2 ≤ i2 ∧ i2 ≤ 2 + k := by
        have hn0 : i2 ≠ 0 := by intro h; subst h; rw [shiftDir_zero] at hs1_u2; exact hu2_ne1 (Fin.ext (hs1_u2.symm.trans hs1_p0))
        have hn1 : i2 ≠ 1 := by intro h; subst h; rw [shiftDir_one] at hs1_u2; exact hu1_ne_u2 (Fin.ext hs1_u2)
        have hnm : i2 ≠ 3 + k := by intro h; subst h; exact hu2_ne0 (Fin.ext (hs1_u2.symm.trans hs1_pm))
        omega
      let g0 := i2 - 2
      let g1 := k - g0
      have hge4 : ∀ i, i < 4 + k → i ≠ 0 → i ≠ 1 → i ≠ i2 → i ≠ 3 + k →
          4 ≤ (s1.pos (shiftDir j d' i)).val := by
        intro i hi hn0 hn1 hn2 hnm
        have h0' : (s1.pos (shiftDir j d' i)).val ≠ 1 := fun h =>
          shiftDir_ne_of_lt j d' hi (by omega : 0 < 4 + k) hn0 (s1.pos_inj (Fin.ext (h.trans hs1_p0.symm)))
        have h1' : (s1.pos (shiftDir j d' i)).val ≠ u1.val := fun h =>
          shiftDir_ne_of_lt j d' hi (by omega : 1 < 4 + k) hn1 (s1.pos_inj (Fin.ext h))
        have h2' : (s1.pos (shiftDir j d' i)).val ≠ u2.val := fun h =>
          shiftDir_ne_of_lt j d' hi hi2_lt hn2 (s1.pos_inj (Fin.ext (h.trans hs1_u2.symm)))
        have h3' : (s1.pos (shiftDir j d' i)).val ≠ 0 := fun h =>
          shiftDir_ne_of_lt j d' hi (by omega : 3 + k < 4 + k) hnm (s1.pos_inj (Fin.ext (h.trans hs1_pm.symm)))
        have := u1.isLt; dsimp [u2] at h2'; omega
      have hm4 : IsMacro4 s1 d' ⟨1, by omega⟩ u1 u2 ⟨0, by omega⟩ g0 g1 0 := by
        refine ⟨hs1_dir, by omega, Ne.symm hu1_ne1, Ne.symm hu2_ne1,
          by intro h; have := congrArg Fin.val h; dsimp at this; omega,
          hu1_ne_u2, hu1_ne0, hu2_ne0, by omega, by omega,
          by rw [shiftDir_zero, hs1_st]; exact hs1_p0,
          by rw [hs1_st, shiftDir_one],
          fun i h1 h2 => by rw [hs1_st]; exact hge4 i (by omega) (by omega) (by omega) (by omega) (by omega),
          by rw [hs1_st, show 2 + g0 = i2 from by omega]; exact hs1_u2,
          fun i h1 h2 => by rw [hs1_st]; exact hge4 i (by omega) (by omega) (by omega) (by omega) (by omega),
          by rw [hs1_st, show 3 + g0 + g1 = 3 + k from by omega]; exact hs1_pm,
          fun i h1 h2 => absurd h1 (by omega)⟩
      rcases htrace_01 s1 d' u1 u2 g0 g1 hm4 with ⟨T, hT1, hTmid, hT01, hTdir⟩
      have hret := zero_one_return_theorem (m := 4) (n := 4 + k) (by omega) (by omega) s0 (1 + T) (by omega) h0
        (fun i h1 h2 => by
          have h1' : stepIter G i s0 = stepIter G (i - 1) s1 := by
            have : i = 1 + (i - 1) := by omega
            conv => lhs; rw [this, stepIter_add]
            rfl
          rw [h1']; exact hTmid (i - 1) (by omega))
        (by rw [stepIter_add]; exact hT01)
        (by rw [stepIter_add]; exact hTdir)
      exact hret.2.2
  -- Step 2: Every `IsZeroOneSwap` is contractible (via `swap01` if `1 → 0`):
  have hswap_con : ∀ s0 : State (4 + k), IsZeroOneSwap s0 → IsContractible G s0 := by
    intro s0 ht
    rcases ht with h01 | h10
    · exact h01_con s0 h01
    · let σ := swap01 (by omega : 2 ≤ 4 + k)
      have hinv := swap01_involution (by omega : 2 ≤ 4 + k)
      have hauto := swap01_adj (m := 4) (n := 4 + k) (by omega) (by omega)
      rw [← isContractible_applyInvolution (by omega) G σ hinv hauto]
      exact h01_con _ ⟨by dsimp only [applyInvolution, σ, swap01]; rw [if_neg (by rw [h10.1]; omega), if_pos h10.1],
        by dsimp only [applyInvolution, σ, swap01]; rw [if_pos h10.2]⟩
  -- Step 3: Any state `s` either has a 6-cycle or hits a prerefractive state (`IsMacro4`)!
  intro s
  by_cases hall : ∀ t < 6, ¬ IsPrerefractive G (stepIter G t s)
  · have h6 := all_refract_six_cycle (by omega) G s hall
    rw [isContractible_iff_of_period (by omega) G ⟨by omega, h6.1⟩]
    exact h6.2.1
  · have hex : ∃ t < 6, IsPrerefractive G (stepIter G t s) :=
      Classical.byContradiction fun h => hall (fun t ht hp => h ⟨t, ht, hp⟩)
    rcases hex with ⟨t, _, hpre⟩
    rw [← isContractible_stepIter_iff (by omega) G s t]
    let st := stepIter G t s
    let d := st.dir
    have hne01 : st.pos st.stone ≠ st.pos (shiftPos st.stone d) := fun h =>
      shiftPos_ne_self (by omega) st.stone d (st.pos_inj h.symm)
    have hpre' := (complN_KmMinusE_adj_false _ _ hne01).mp hpre
    let v0 : Fin 4 := ⟨(st.pos st.stone).val, hpre'.1⟩
    let v1 : Fin 4 := ⟨(st.pos (shiftPos st.stone d)).val, hpre'.2.1⟩
    have hv01_val : v0.val ≠ v1.val := fun h => hne01 (Fin.ext h)
    have hv01 : v0 ≠ v1 := fun h => hv01_val (congrArg Fin.val h)
    rcases fin4_exists_two_others v0 v1 hv01 with ⟨a, b, h0a, h0b, h1a, h1b, hab⟩
    rcases exists_shiftDir st.stone (st.inv ⟨a.val, by omega⟩) d with ⟨ia, hia_lt, hia_eq⟩
    rcases exists_shiftDir st.stone (st.inv ⟨b.val, by omega⟩) d with ⟨ib, hib_lt, hib_eq⟩
    have hst_a : (st.pos (shiftDir st.stone d ia)).val = a.val := by rw [hia_eq, st.right_inv]
    have hst_b : (st.pos (shiftDir st.stone d ib)).val = b.val := by rw [hib_eq, st.right_inv]
    have hia_ge2 : 2 ≤ ia := by
      have hn0 : ia ≠ 0 := by intro h; subst h; rw [shiftDir_zero] at hst_a; exact h0a (Fin.ext hst_a)
      have hn1 : ia ≠ 1 := by intro h; subst h; rw [shiftDir_one] at hst_a; exact h1a (Fin.ext hst_a)
      omega
    have hib_ge2 : 2 ≤ ib := by
      have hn0 : ib ≠ 0 := by intro h; subst h; rw [shiftDir_zero] at hst_b; exact h0b (Fin.ext hst_b)
      have hn1 : ib ≠ 1 := by intro h; subst h; rw [shiftDir_one] at hst_b; exact h1b (Fin.ext hst_b)
      omega
    have hiab_ne : ia ≠ ib := fun h => hab (Fin.ext (by rw [← hst_a, ← hst_b, h]))
    -- Put the smaller offset as `v2` and the larger as `v3`:
    have hordered : ∃ (v2 v3 : Fin 4) (i2 i3 : Nat),
        2 ≤ i2 ∧ i2 < i3 ∧ i3 < 4 + k ∧
        v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
        (st.pos (shiftDir st.stone d i2)).val = v2.val ∧
        (st.pos (shiftDir st.stone d i3)).val = v3.val := by
      by_cases hlt : ia < ib
      · exact ⟨a, b, ia, ib, hia_ge2, hlt, hib_lt, h0a, h0b, h1a, h1b, hab, hst_a, hst_b⟩
      · exact ⟨b, a, ib, ia, hib_ge2, by omega, hia_lt, h0b, h0a, h1b, h1a, Ne.symm hab, hst_b, hst_a⟩
    rcases hordered with ⟨v2, v3, i2, i3, hi2_ge, hi23, hi3_lt, h02, h03, h12, h13, h23, hst_2, hst_3⟩
    let g0 := i2 - 2
    let g1 := i3 - i2 - 1
    let g2 := k - g0 - g1
    have hge4 : ∀ i, i < 4 + k → i ≠ 0 → i ≠ 1 → i ≠ i2 → i ≠ i3 →
        4 ≤ (st.pos (shiftDir st.stone d i)).val := by
      intro i hi hn0 hn1 hn2 hn3
      have h0' : (st.pos (shiftDir st.stone d i)).val ≠ v0.val := fun h =>
        shiftDir_ne_of_lt st.stone d hi (by omega : 0 < 4 + k) hn0 (st.pos_inj (Fin.ext h))
      have h1' : (st.pos (shiftDir st.stone d i)).val ≠ v1.val := fun h =>
        shiftDir_ne_of_lt st.stone d hi (by omega : 1 < 4 + k) hn1 (st.pos_inj (Fin.ext h))
      have h2' : (st.pos (shiftDir st.stone d i)).val ≠ v2.val := fun h =>
        shiftDir_ne_of_lt st.stone d hi (by omega) hn2 (st.pos_inj (Fin.ext (h.trans hst_2.symm)))
      have h3' : (st.pos (shiftDir st.stone d i)).val ≠ v3.val := fun h =>
        shiftDir_ne_of_lt st.stone d hi hi3_lt hn3 (st.pos_inj (Fin.ext (h.trans hst_3.symm)))
      have h4cov := fin4_exhaustive v0 v1 v2 v3 hv01 h02 h03 h12 h13 h23
      by_cases hlt4 : (st.pos (shiftDir st.stone d i)).val < 4
      · rcases h4cov ⟨(st.pos (shiftDir st.stone d i)).val, hlt4⟩ with h | h | h | h
        · exact absurd (congrArg Fin.val h) h0'
        · exact absurd (congrArg Fin.val h) h1'
        · exact absurd (congrArg Fin.val h) h2'
        · exact absurd (congrArg Fin.val h) h3'
      · omega
    have hm4 : IsMacro4 st d v0 v1 v2 v3 g0 g1 g2 :=
      ⟨rfl, by omega, hv01, h02, h03, h12, h13, h23, hpre'.2.2.1, hpre'.2.2.2, rfl, rfl,
        fun i h1 h2 => hge4 i (by omega) (by omega) (by omega) (by omega) (by omega),
        by rw [show 2 + g0 = i2 from by omega]; exact hst_2,
        fun i h1 h2 => hge4 i (by omega) (by omega) (by omega) (by omega) (by omega),
        by rw [show 3 + g0 + g1 = i3 from by omega]; exact hst_3,
        fun i h1 h2 => hge4 i (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have hpar_odd : xor (xor (decide (g0 % 2 = 1)) (decide (g1 % 2 = 1))) (decide (g2 % 2 = 1)) = true := by
      have htot : (g0 + g1 + g2) % 2 = 1 := by dsimp [g0, g1, g2, k]; omega
      by_cases h0 : g0 % 2 = 1 <;> by_cases h1 : g1 % 2 = 1 <;> by_cases h2 : g2 % 2 = 1 <;>
        simp [h0, h1, h2] <;> omega
    have hhits := hits4Par_all v0 v1 v2 v3 _ _ _ hv01 h02 h03 h12 h13 h23
      hpre'.2.2.1 hpre'.2.2.2 hpar_odd
    rcases hits4Par_sound 7 st d v0 v1 v2 v3 g0 g1 g2 hm4 hhits with ⟨t2, ht2⟩
    rw [← isContractible_stepIter_iff (by omega) G st t2]
    exact hswap_con _ ht2

/-! ### Section 7: Headline Theorems (Theorem 4 & Infinite Disproof of Conjecture 8.3) -/

/-- **Theorem 4 (Complete Characterization of `compl_n(K_m - e)`)**:
For all `m ≥ 3` and `n ≥ m`, `compl_n(K_m - e)` is ensnaring if and only if:
- `m ∈ {3, 4}` and `n - m` is odd, OR
- `m ≥ 5` and `n = m + 1`. -/
theorem compl_KmMinusE_iff {m n : Nat} (hm : 3 ≤ m) (hmn : m ≤ n) :
    IsEnsnaring (SimpleGraph.complN m n (KmMinusE m)) ↔
      ((m = 3 ∨ m = 4) ∧ (n - m) % 2 = 1) ∨ (5 ≤ m ∧ n = m + 1) := by
  constructor
  · intro hens
    by_cases hnm : n = m
    · subst hnm; exact absurd hens (compl_KmMinusE_n_eq_m_not_ensnaring hm)
    by_cases hev : (n - m) % 2 = 0
    · have hEq : n = m + 2 + 2 * ((n - m - 2) / 2) := by omega
      rw [hEq] at hens
      exact absurd hens (compl_KmMinusE_even_gap_not_ensnaring hm ((n - m - 2) / 2))
    · by_cases hm5 : 5 ≤ m
      · by_cases h1 : n = m + 1
        · exact Or.inr ⟨hm5, h1⟩
        · have hEq : n = m + 3 + 2 * ((n - m - 3) / 2) := by omega
          rw [hEq] at hens
          exact absurd hens (compl_KmMinusE_odd_gap_not_ensnaring hm5 ((n - m - 3) / 2))
      · exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨hm34, hodd⟩ | ⟨hm5, hnm1⟩)
    · rcases hm34 with rfl | rfl
      · have hEq : n = 3 + (2 * ((n - 3) / 2) + 1) := by omega
        rw [hEq]; exact compl_KmMinusE_3_odd_ensnaring ((n - 3) / 2)
      · have hEq : n = 4 + (2 * ((n - 4) / 2) + 1) := by omega
        rw [hEq]; exact compl_KmMinusE_4_odd_ensnaring ((n - 4) / 2)
    · rw [hnm1]; exact compl_KmMinusE_m_plus_1_ensnaring (by omega)

/-- **Corollary of Theorem 4 (Infinite Family Disproving Defant–Liu Conjecture 8.3)**:
For **every** `m ≥ 5`, `compl_{m+1}(K_m - e)` is ensnaring, whereas `compl_n(K_m - e)` is
**not ensnaring** for every `n ≥ m + 2` (including all `n = m + 3, m + 5, ...` of the same parity
as `m + 1`). -/
theorem disproof_conjecture_8_3 (m : Nat) (hm : 5 ≤ m) :
    IsEnsnaring (SimpleGraph.complN m (m + 1) (KmMinusE m)) ∧
    ∀ n : Nat, m + 2 ≤ n → ¬ IsEnsnaring (SimpleGraph.complN m n (KmMinusE m)) := by
  refine ⟨compl_KmMinusE_m_plus_1_ensnaring (by omega), ?_⟩
  intro n hmn hens
  have hiff := (compl_KmMinusE_iff (by omega) (by omega)).mp hens
  omega

end Billiards.ToricRefraction
