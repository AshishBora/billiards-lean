/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Core Definitions for Toric Combinatorial Refraction Billiards

Implements the exact finite combinatorial model of Defant & Liu (2025),
*Homology in Combinatorial Refraction Billiards* (`arXiv:2502.06013`):
- Simple graphs `SimpleGraph n`, universal vertices, `joinK2`, and `complN`
- Stone diagrams `State n` (bijective vertex placements on `Cycle_n` + stone position & orientation)
- Refractive toric promotion `refractStep` (`Θ_G`), conjugation symmetry (Lemma 5.1), bijectivity,
  and finiteness/periodicity
- Exact integer net displacements (`netReplica`, `netStone`), winding numbers (`windingReplica`,
  `windingStone`), conservation of total winding, and graph classes (`IsContractible`,
  `IsEnsnaring`, `IsExpelling`, `IsRevolutionary`).
-/

namespace Billiards.ToricRefraction

/-- A finite simple graph on `Fin n`, represented by a symmetric irreflexive Boolean adjacency. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

namespace SimpleGraph

/-- A vertex `x` is universal in `G` if it is adjacent to every other vertex. -/
def IsUniversal {n : Nat} (G : SimpleGraph n) (x : Fin n) : Prop :=
  ∀ v : Fin n, v ≠ x → G.adj x v = true

/-- Join of `G` with `K₂`: adjoins two universal vertices `n` and `n + 1` to `G`. -/
def joinK2 {n : Nat} (G : SimpleGraph n) : SimpleGraph (n + 2) where
  adj u v :=
    if u = v then false
    else if hu : u.val < n then
      if hv : v.val < n then G.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else true
    else true
  symm u v := by
    by_cases heq : u = v
    · subst heq; simp
    · have hne : v ≠ u := Ne.symm heq
      simp only [heq, hne, ↓reduceIte]
      by_cases hu : u.val < n <;> by_cases hv : v.val < n <;> simp [hu, hv, G.symm]
  loopless u := by simp

/-- The `n`-vertex complement `compl_n(H)` of an `m`-vertex graph `H` (Defant–Liu §8):
its complement is the disjoint union of `H` on `{0, …, m-1}` and `n - m` isolated vertices.
Equivalently, vertices `≥ m` are universal, and vertices `< m` carry the complement of `H`. -/
def complN (m n : Nat) (H : SimpleGraph m) : SimpleGraph n where
  adj u v :=
    if u = v then false
    else if hu : u.val < m then
      if hv : v.val < m then !(H.adj ⟨u.val, hu⟩ ⟨v.val, hv⟩)
      else true
    else true
  symm u v := by
    by_cases heq : u = v
    · subst heq; simp
    · have hne : v ≠ u := Ne.symm heq
      simp only [heq, hne, ↓reduceIte]
      by_cases hu : u.val < m <;> by_cases hv : v.val < m <;> simp [hu, hv, H.symm]
  loopless u := by simp

theorem complN_isUniversal {m n : Nat} (H : SimpleGraph m) (x : Fin n) (hx : m ≤ x.val) :
    (complN m n H).IsUniversal x := by
  intro v hv
  have hne : x ≠ v := Ne.symm hv
  have hnot : ¬ (x.val < m) := Nat.not_lt.mpr hx
  simp [complN, hne, hnot]

theorem joinK2_isUniversal_left {n : Nat} (G : SimpleGraph n) :
    (joinK2 G).IsUniversal ⟨n, by omega⟩ := by
  intro v hv
  have hne : (⟨n, by omega⟩ : Fin (n + 2)) ≠ v := Ne.symm hv
  simp [joinK2, hne]

theorem joinK2_isUniversal_right {n : Nat} (G : SimpleGraph n) :
    (joinK2 G).IsUniversal ⟨n + 1, by omega⟩ := by
  intro v hv
  have hne : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ v := Ne.symm hv
  have hnot : ¬ (n + 1 < n) := by omega
  simp [joinK2, hne, hnot]

theorem complN_add_two_eq_joinK2 {m n : Nat} (hmn : m ≤ n) (H : SimpleGraph m) :
    complN m (n + 2) H = joinK2 (complN m n H) := by
  have hadj : (complN m (n + 2) H).adj = (joinK2 (complN m n H)).adj := by
    funext u v
    by_cases heq : u = v
    · subst heq; simp [complN, joinK2]
    · simp only [complN, joinK2, heq, ↓reduceIte]
      by_cases hu : u.val < n <;> by_cases hv : v.val < n
      · simp only [hu, hv, ↓reduceDIte]
        have hne' : (⟨u.val, hu⟩ : Fin n) ≠ ⟨v.val, hv⟩ := by
          intro h; apply heq; exact Fin.ext (by simpa using congrArg Fin.val h)
        simp [hne']
      · simp only [hu, hv, ↓reduceDIte]
        have hvm : ¬ (v.val < m) := by omega
        by_cases hum : u.val < m <;> simp [hum, hvm]
      · simp only [hu, ↓reduceDIte]
        have hum : ¬ (u.val < m) := by omega
        simp [hum]
      · simp only [hu, ↓reduceDIte]
        have hum : ¬ (u.val < m) := by omega
        simp [hum]
  cases hc : complN m (n + 2) H
  cases hj : joinK2 (complN m n H)
  simp only [hc, hj] at hadj
  subst hadj
  rfl

end SimpleGraph

/-! ### Cyclic Arithmetic on `Fin n` -/

/-- Sign of stone orientation: `true` = clockwise (`+1`), `false` = counterclockwise (`-1`). -/
def dirSign (d : Bool) : Int := if d then 1 else -1

@[simp] theorem dirSign_not (d : Bool) : dirSign (!d) = -dirSign d := by
  cases d <;> rfl

/-- Cyclic step by `+1` (`d = true`) or `-1` (`d = false`) on `Fin n`. -/
def shiftPos {n : Nat} (j : Fin n) (d : Bool) : Fin n :=
  if d then ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  else ⟨(j.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

theorem shiftPos_true_val {n : Nat} (j : Fin n) :
    (shiftPos j true).val = (j.val + 1) % n := rfl

theorem shiftPos_false_val {n : Nat} (j : Fin n) :
    (shiftPos j false).val = (j.val + n - 1) % n := rfl

theorem shiftPos_inv {n : Nat} (j : Fin n) (d : Bool) :
    shiftPos (shiftPos j d) (!d) = j := by
  apply Fin.ext
  have hj := j.isLt
  cases d
  · simp only [Bool.not_false, shiftPos_true_val, shiftPos_false_val]
    by_cases h0 : j.val = 0
    · rw [h0]
      have h1 : (0 + n - 1) % n = n - 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : j.val + n - 1 = n + (j.val - 1) := by omega
      have hlt : j.val - 1 < n := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      have h2 : j.val - 1 + 1 = j.val := by omega
      rw [h2, Nat.mod_eq_of_lt hj]
  · simp only [Bool.not_true, shiftPos_false_val, shiftPos_true_val]
    by_cases h1 : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1]
      have h2 : j.val + 1 + n - 1 = j.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have heq : j.val + 1 = n := by omega
      rw [heq, Nat.mod_self]
      have h2 : 0 + n - 1 = j.val := by omega
      rw [h2, Nat.mod_eq_of_lt hj]

theorem shiftPos_inj {n : Nat} (d : Bool) {j k : Fin n} (h : shiftPos j d = shiftPos k d) :
    j = k := by
  have := congrArg (fun x => shiftPos x (!d)) h
  simpa [shiftPos_inv] using this

theorem shiftPos_ne_self {n : Nat} (hn : 2 ≤ n) (j : Fin n) (d : Bool) :
    shiftPos j d ≠ j := by
  intro h
  have hv := congrArg Fin.val h
  have hj := j.isLt
  cases d
  · simp only [shiftPos_false_val] at hv
    by_cases h0 : j.val = 0
    · rw [h0] at hv; simp at hv; omega
    · have h1 : j.val + n - 1 = n + (j.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · simp only [shiftPos_true_val] at hv
    by_cases h1 : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have heq : j.val + 1 = n := by omega
      rw [heq, Nat.mod_self] at hv; omega

theorem shiftPos_twice_ne_self {n : Nat} (hn : 3 ≤ n) (j : Fin n) (d : Bool) :
    shiftPos (shiftPos j d) d ≠ j := by
  intro h
  have h1 : shiftPos (shiftPos (shiftPos j d) d) (!d) = shiftPos j (!d) :=
    congrArg (fun x => shiftPos x (!d)) h
  rw [shiftPos_inv] at h1
  have hv := congrArg Fin.val h1
  have hj := j.isLt
  cases d
  · simp only [Bool.not_false, shiftPos_false_val, shiftPos_true_val] at hv
    by_cases h0 : j.val = 0
    · rw [h0] at hv
      have ha : (0 + n - 1) % n = n - 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hb : (0 + 1) % n = 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases htop : j.val + 1 < n
      · have ha : (j.val + n - 1) % n = j.val - 1 := by
          have : j.val + n - 1 = n + (j.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [ha, Nat.mod_eq_of_lt htop] at hv; omega
      · have heq : j.val + 1 = n := by omega
        have ha : (j.val + n - 1) % n = j.val - 1 := by
          have : j.val + n - 1 = n + (j.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [ha, heq, Nat.mod_self] at hv; omega
  · simp only [Bool.not_true, shiftPos_true_val, shiftPos_false_val] at hv
    by_cases h0 : j.val = 0
    · rw [h0] at hv
      have ha : (0 + 1) % n = 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hb : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · by_cases htop : j.val + 1 < n
      · have hb : (j.val + n - 1) % n = j.val - 1 := by
          have : j.val + n - 1 = n + (j.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt htop, hb] at hv; omega
      · have heq : j.val + 1 = n := by omega
        have hb : (j.val + n - 1) % n = j.val - 1 := by
          have : j.val + n - 1 = n + (j.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [heq, Nat.mod_self, hb] at hv; omega

theorem shiftPos_mod_int {n : Nat} (j : Fin n) (d : Bool) :
    ((j.val : Int) + dirSign d) % (n : Int) = ((shiftPos j d).val : Int) := by
  have hj := j.isLt
  cases d
  · simp only [dirSign, Bool.false_eq_true, ↓reduceIte, shiftPos_false_val]
    by_cases h0 : j.val = 0
    · rw [h0]
      have hlt : n - 1 < n := by omega
      have hnat : (0 + n - 1) % n = n - 1 := by rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]
      rw [hnat]
      have hsub : ((0 : Nat) : Int) + -1 = ((n - 1 : Nat) : Int) - (n : Int) := by omega
      rw [hsub]
      have hmod : (((n - 1 : Nat) : Int) - (n : Int)) % (n : Int) = ((n - 1 : Nat) : Int) % (n : Int) := by
        rw [Int.sub_eq_add_neg, Int.add_emod, Int.neg_emod_self, Int.add_zero, Int.emod_emod]
      rw [hmod]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · have h1 : j.val + n - 1 = n + (j.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hsub : (j.val : Int) + -1 = ((j.val - 1 : Nat) : Int) := by omega
      rw [hsub]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  · simp only [dirSign, ↓reduceIte, shiftPos_true_val]
    by_cases h1 : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · have heq : j.val + 1 = n := by omega
      rw [heq, Nat.mod_self]
      have hcast : (j.val : Int) + 1 = (n : Int) := by omega
      rw [hcast, Int.emod_self]
      rfl

/-- Clockwise cyclic distance from `a` to `b` on `Fin n`, in `{0, …, n - 1}`. -/
def cyclicDist {n : Nat} (a b : Fin n) : Nat :=
  (b.val + n - a.val) % n

theorem cyclicDist_lt {n : Nat} (a b : Fin n) : cyclicDist a b < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

theorem cyclicDist_eq_zero_iff {n : Nat} (a b : Fin n) :
    cyclicDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    have ha := a.isLt; have hb := b.isLt
    unfold cyclicDist at h
    apply Fin.ext
    by_cases hle : a.val ≤ b.val
    · have h1 : b.val + n - a.val = n + (b.val - a.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h; subst h
    unfold cyclicDist
    have h1 : a.val + n - a.val = n := by omega
    rw [h1, Nat.mod_self]

theorem cyclicDist_shiftPos_right_true {n : Nat} (a b : Fin n) :
    cyclicDist a (shiftPos b true) = (cyclicDist a b + 1) % n := by
  unfold cyclicDist
  have ha := a.isLt; have hb := b.isLt
  simp only [shiftPos_true_val]
  by_cases h1 : b.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : b.val + 1 + n - a.val = (b.val + n - a.val) + 1 := by omega
    rw [h2, Nat.mod_add_mod]
  · have heq : b.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have h2 : (b.val + n - a.val) + 1 = (0 + n - a.val) + n := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h2, Nat.add_mod_right]

theorem cyclicDist_shiftPos_right_false {n : Nat} (a b : Fin n) :
    cyclicDist a (shiftPos b false) = (cyclicDist a b + n - 1) % n := by
  have h := cyclicDist_shiftPos_right_true a (shiftPos b false)
  rw [show shiftPos (shiftPos b false) true = b from shiftPos_inv b false] at h
  have hlt1 := cyclicDist_lt a (shiftPos b false)
  have hlt2 := cyclicDist_lt a b
  have ha := a.isLt
  by_cases h0 : cyclicDist a (shiftPos b false) + 1 < n
  · rw [Nat.mod_eq_of_lt h0] at h
    rw [h]
    have h1 : cyclicDist a (shiftPos b false) + 1 + n - 1 = cyclicDist a (shiftPos b false) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
  · have heq : cyclicDist a (shiftPos b false) + 1 = n := by omega
    rw [heq, Nat.mod_self] at h
    rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cyclicDist_shiftPos_left_true {n : Nat} (a b : Fin n) :
    cyclicDist (shiftPos a true) b = (cyclicDist a b + n - 1) % n := by
  unfold cyclicDist
  have ha := a.isLt; have hb := b.isLt
  simp only [shiftPos_true_val]
  by_cases h1 : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1]
    have h2 : b.val + n - (a.val + 1) + n = (b.val + n - a.val) + n - 1 := by omega
    by_cases hle : a.val ≤ b.val
    · have : (b.val + n - a.val) % n = b.val - a.val := by
        have h3 : b.val + n - a.val = n + (b.val - a.val) := by omega
        rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      by_cases heq : a.val = b.val
      · rw [heq]; have h3 : b.val + n - (b.val + 1) = n - 1 := by omega
        have h4 : b.val - b.val + n - 1 = n - 1 := by omega
        rw [h3, h4]
      · have h3 : b.val + n - (a.val + 1) = n + (b.val - a.val - 1) := by omega
        have h4 : b.val - a.val + n - 1 = n + (b.val - a.val - 1) := by omega
        rw [h3, h4]
    · have hlt : b.val + n - (a.val + 1) < n := by omega
      have hlt2 : b.val + n - a.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2]
      have h3 : b.val + n - a.val + n - 1 = n + (b.val + n - (a.val + 1)) := by omega
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · have heq : a.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have h2 : b.val + n - 0 = n + b.val := by omega
    rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    have h3 : b.val + n - a.val = b.val + 1 := by omega
    rw [h3]
    by_cases hb1 : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hb1]
      have h4 : b.val + 1 + n - 1 = n + b.val := by omega
      rw [h4, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    · have hbe : b.val + 1 = n := by omega
      rw [hbe, Nat.mod_self]
      have h4 : 0 + n - 1 = b.val := by omega
      rw [h4, Nat.mod_eq_of_lt hb]

theorem cyclicDist_shiftPos_left_false {n : Nat} (a b : Fin n) :
    cyclicDist (shiftPos a false) b = (cyclicDist a b + 1) % n := by
  have h := cyclicDist_shiftPos_left_true (shiftPos a false) b
  rw [show shiftPos (shiftPos a false) true = a from shiftPos_inv a false] at h
  have hlt1 := cyclicDist_lt (shiftPos a false) b
  have hlt2 := cyclicDist_lt a b
  have ha := a.isLt
  by_cases h0 : cyclicDist (shiftPos a false) b = 0
  · rw [h0] at h ⊢
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h
    rw [h]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, Nat.mod_self]
  · have h1 : cyclicDist (shiftPos a false) b + n - 1 = n + (cyclicDist (shiftPos a false) b - 1) := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
    rw [h]
    have h2 : cyclicDist (shiftPos a false) b - 1 + 1 = cyclicDist (shiftPos a false) b := by omega
    rw [h2, Nat.mod_eq_of_lt hlt1]

/-! ### Stone Diagrams (`State n`) and Refractive Toric Promotion (`Θ_G`) -/

/-- A stone diagram on `Cycle_n`: a bijection `pos : Fin n ≃ Fin n` (with inverse `inv`)
placing replica `pos k` at cycle position `k`, a stone at `stone : Fin n`, and an orientation
`dir : Bool` (`true` = clockwise `+1`, `false` = counterclockwise `-1`). -/
structure State (n : Nat) where
  pos : Fin n → Fin n
  inv : Fin n → Fin n
  left_inv : ∀ i, inv (pos i) = i
  right_inv : ∀ v, pos (inv v) = v
  stone : Fin n
  dir : Bool

namespace State

theorem ext_iff {n : Nat} {s₁ s₂ : State n} :
    s₁ = s₂ ↔ s₁.pos = s₂.pos ∧ s₁.stone = s₂.stone ∧ s₁.dir = s₂.dir := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hpos, hstone, hdir⟩
    cases s₁ with
    | mk pos₁ inv₁ li₁ ri₁ st₁ d₁ =>
      cases s₂ with
      | mk pos₂ inv₂ li₂ ri₂ st₂ d₂ =>
        simp only at hpos hstone hdir
        subst hpos hstone hdir
        have hinv : inv₁ = inv₂ := by
          funext v
          have := li₁ (inv₂ v)
          rw [ri₂ v] at this
          exact this
        subst hinv
        rfl

theorem ext {n : Nat} {s₁ s₂ : State n}
    (hpos : s₁.pos = s₂.pos) (hstone : s₁.stone = s₂.stone) (hdir : s₁.dir = s₂.dir) :
    s₁ = s₂ :=
  ext_iff.mpr ⟨hpos, hstone, hdir⟩

theorem pos_inj {n : Nat} (s : State n) {i j : Fin n} (h : s.pos i = s.pos j) : i = j := by
  have := congrArg s.inv h
  simpa [s.left_inv] using this

theorem inv_inj {n : Nat} (s : State n) {u v : Fin n} (h : s.inv u = s.inv v) : u = v := by
  have := congrArg s.pos h
  simpa [s.right_inv] using this

/-- Swap the values of `f` at `i` and `j`. -/
def swapAt {n : Nat} (f : Fin n → Fin n) (i j : Fin n) : Fin n → Fin n :=
  fun k => if k = i then f j else if k = j then f i else f k

/-- Swap the values `a` and `b` in the output of `g`. -/
def swapVal {n : Nat} (g : Fin n → Fin n) (a b : Fin n) : Fin n → Fin n :=
  fun v => if v = a then g b else if v = b then g a else g v

theorem swapAt_swapAt {n : Nat} (f : Fin n → Fin n) (i j : Fin n) :
    swapAt (swapAt f i j) i j = f := by
  funext k
  unfold swapAt
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij; simp
    · simp [Ne.symm hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

theorem swapAt_comm {n : Nat} (f : Fin n → Fin n) (i j : Fin n) :
    swapAt f i j = swapAt f j i := by
  funext k
  unfold swapAt
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj; simp
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]

/-- Swap the replicas at positions `i` and `j` of a stone diagram. -/
def swapPositions {n : Nat} (s : State n) (i j : Fin n) : State n where
  pos := swapAt s.pos i j
  inv := swapVal s.inv (s.pos i) (s.pos j)
  left_inv k := by
    unfold swapAt swapVal
    by_cases hki : k = i
    · subst hki
      by_cases hij : s.pos k = s.pos j
      · have : k = j := s.pos_inj hij; subst this; simp [s.left_inv]
      · simp [Ne.symm hij, s.left_inv]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, s.left_inv]
      · have h1 : s.pos k ≠ s.pos i := fun h => hki (s.pos_inj h)
        have h2 : s.pos k ≠ s.pos j := fun h => hkj (s.pos_inj h)
        simp [hki, hkj, h1, h2, s.left_inv]
  right_inv v := by
    unfold swapAt swapVal
    by_cases h1 : v = s.pos i
    · subst h1
      by_cases hij : j = i
      · subst hij; simp [s.left_inv]
      · simp [s.left_inv, hij]
    · by_cases h2 : v = s.pos j
      · subst h2
        have hne : s.pos j ≠ s.pos i := h1
        have hji : i ≠ j := fun h => hne (by rw [h])
        simp [h1, s.left_inv]
      · have h3 : s.inv v ≠ i := fun h => h1 (by rw [← h, s.right_inv])
        have h4 : s.inv v ≠ j := fun h => h2 (by rw [← h, s.right_inv])
        simp [h1, h2, h3, h4, s.right_inv]
  stone := s.stone
  dir := s.dir

end State

/-- One step of refractive toric promotion `Θ_G` (Defant–Liu 2025, §2). -/
def refractStep {n : Nat} (G : SimpleGraph n) (s : State n) : State n :=
  let j := s.stone
  let k := shiftPos j s.dir
  let a := s.pos j
  let b := s.pos k
  let swapped := s.swapPositions j k
  if G.adj a b then
    { swapped with stone := j, dir := !s.dir }
  else
    { swapped with stone := k, dir := s.dir }

theorem refractStep_pos {n : Nat} (G : SimpleGraph n) (s : State n) :
    (refractStep G s).pos = State.swapAt s.pos s.stone (shiftPos s.stone s.dir) := by
  unfold refractStep State.swapPositions
  dsimp only
  by_cases h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true <;> simp [h]

theorem refractStep_inv_eq {n : Nat} (G : SimpleGraph n) (s : State n) :
    (refractStep G s).inv =
      State.swapVal s.inv (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) := by
  unfold refractStep State.swapPositions
  dsimp only
  by_cases h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true <;> simp [h]

theorem refractStep_stone_of_true {n : Nat} (G : SimpleGraph n) (s : State n)
    (h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true) :
    (refractStep G s).stone = s.stone := by
  unfold refractStep; simp [h]

theorem refractStep_dir_of_true {n : Nat} (G : SimpleGraph n) (s : State n)
    (h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true) :
    (refractStep G s).dir = !s.dir := by
  unfold refractStep; simp [h]

theorem refractStep_stone_of_false {n : Nat} (G : SimpleGraph n) (s : State n)
    (h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = false) :
    (refractStep G s).stone = shiftPos s.stone s.dir := by
  unfold refractStep; simp [h]

theorem refractStep_dir_of_false {n : Nat} (G : SimpleGraph n) (s : State n)
    (h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = false) :
    (refractStep G s).dir = s.dir := by
  unfold refractStep; simp [h]

/-- Conjugation `D ↦ Dᵀ` reverses the stone's orientation (Defant–Liu Lemma 5.1). -/
def conj {n : Nat} (s : State n) : State n :=
  { s with dir := !s.dir }

@[simp] theorem conj_conj {n : Nat} (s : State n) : conj (conj s) = s := by
  apply State.ext <;> simp [conj]

/-- Lemma 5.1 of Defant–Liu: `Θ_G((Θ_G(D))ᵀ) = Dᵀ`. -/
theorem refractStep_conj_refractStep {n : Nat} (G : SimpleGraph n) (s : State n) :
    refractStep G (conj (refractStep G s)) = conj s := by
  by_cases hadj : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true
  · have hstep1 : refractStep G s =
        { s.swapPositions s.stone (shiftPos s.stone s.dir) with
          stone := s.stone, dir := !s.dir } := by
      unfold refractStep; simp [hadj]
    rw [hstep1]
    have hconj1 : conj { s.swapPositions s.stone (shiftPos s.stone s.dir) with
        stone := s.stone, dir := !s.dir } =
        { s.swapPositions s.stone (shiftPos s.stone s.dir) with
          stone := s.stone, dir := s.dir } := by
      simp [conj]
    rw [hconj1]
    have hba : State.swapAt s.pos s.stone (shiftPos s.stone s.dir) s.stone =
        s.pos (shiftPos s.stone s.dir) := by simp [State.swapAt]
    have hab : State.swapAt s.pos s.stone (shiftPos s.stone s.dir) (shiftPos s.stone s.dir) =
        s.pos s.stone := by
      unfold State.swapAt
      by_cases hkj : shiftPos s.stone s.dir = s.stone
      · rw [hkj]; simp
      · simp [hkj]
    have hsymm : G.adj (s.pos (shiftPos s.stone s.dir)) (s.pos s.stone) = true := by
      rw [G.symm]; exact hadj
    have hcond : G.adj (State.swapAt s.pos s.stone (shiftPos s.stone s.dir) s.stone)
        (State.swapAt s.pos s.stone (shiftPos s.stone s.dir) (shiftPos s.stone s.dir)) = true := by
      rw [hba, hab, hsymm]
    unfold refractStep
    dsimp only [State.swapPositions]
    rw [if_pos hcond]
    apply State.ext
    · exact State.swapAt_swapAt s.pos s.stone (shiftPos s.stone s.dir)
    · rfl
    · rfl
  · have hstep1 : refractStep G s =
        { s.swapPositions s.stone (shiftPos s.stone s.dir) with
          stone := shiftPos s.stone s.dir, dir := s.dir } := by
      unfold refractStep; simp [hadj]
    rw [hstep1]
    have hshift : shiftPos (shiftPos s.stone s.dir) (!s.dir) = s.stone := shiftPos_inv s.stone s.dir
    have hk_val : State.swapAt s.pos s.stone (shiftPos s.stone s.dir) (shiftPos s.stone s.dir) =
        s.pos s.stone := by
      unfold State.swapAt
      by_cases hkj : shiftPos s.stone s.dir = s.stone
      · rw [hkj]; simp
      · simp [hkj]
    have hj_val : State.swapAt s.pos s.stone (shiftPos s.stone s.dir) s.stone =
        s.pos (shiftPos s.stone s.dir) := by simp [State.swapAt]
    have hcond : G.adj (State.swapAt s.pos s.stone (shiftPos s.stone s.dir) (shiftPos s.stone s.dir))
        (State.swapAt s.pos s.stone (shiftPos s.stone s.dir) (shiftPos (shiftPos s.stone s.dir) (!s.dir))) = false := by
      rw [hshift, hk_val, hj_val]
      cases h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir))
      · rfl
      · exact absurd h hadj
    unfold refractStep conj
    dsimp only [State.swapPositions]
    rw [if_neg (by rw [hcond]; decide)]
    apply State.ext
    · dsimp only
      rw [hshift, State.swapAt_comm (State.swapAt s.pos s.stone (shiftPos s.stone s.dir)) (shiftPos s.stone s.dir) s.stone,
          State.swapAt_swapAt]
    · exact hshift
    · rfl

/-- Explicit inverse of `refractStep G`. -/
def refractStepInv {n : Nat} (G : SimpleGraph n) (s : State n) : State n :=
  conj (refractStep G (conj s))

theorem refractStepInv_left {n : Nat} (G : SimpleGraph n) (s : State n) :
    refractStepInv G (refractStep G s) = s := by
  unfold refractStepInv
  rw [refractStep_conj_refractStep, conj_conj]

theorem refractStepInv_right {n : Nat} (G : SimpleGraph n) (s : State n) :
    refractStep G (refractStepInv G s) = s := by
  unfold refractStepInv
  have h := refractStep_conj_refractStep G (conj s)
  rw [conj_conj] at h
  exact h

theorem refractStep_inj {n : Nat} (G : SimpleGraph n) {s₁ s₂ : State n}
    (h : refractStep G s₁ = refractStep G s₂) : s₁ = s₂ := by
  have := congrArg (refractStepInv G) h
  simpa [refractStepInv_left] using this

/-- Iterate `refractStep G` `t` times. -/
def stepIter {n : Nat} (G : SimpleGraph n) : Nat → State n → State n
  | 0, s => s
  | t + 1, s => stepIter G t (refractStep G s)

@[simp] theorem stepIter_zero {n : Nat} (G : SimpleGraph n) (s : State n) :
    stepIter G 0 s = s := rfl

theorem stepIter_succ {n : Nat} (G : SimpleGraph n) (t : Nat) (s : State n) :
    stepIter G (t + 1) s = stepIter G t (refractStep G s) := rfl

theorem stepIter_succ_right {n : Nat} (G : SimpleGraph n) (t : Nat) (s : State n) :
    stepIter G (t + 1) s = refractStep G (stepIter G t s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => exact ih (refractStep G s)

theorem stepIter_add {n : Nat} (G : SimpleGraph n) (a b : Nat) (s : State n) :
    stepIter G (a + b) s = stepIter G b (stepIter G a s) := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, stepIter_succ, ih (refractStep G s), ← stepIter_succ]

theorem stepIter_inj {n : Nat} (G : SimpleGraph n) (t : Nat) {s₁ s₂ : State n}
    (h : stepIter G t s₁ = stepIter G t s₂) : s₁ = s₂ := by
  induction t generalizing s₁ s₂ with
  | zero => exact h
  | succ t ih => exact refractStep_inj G (ih h)

theorem stepIter_mul_period {n : Nat} (G : SimpleGraph n) {s : State n} {P : Nat}
    (hP : stepIter G P s = s) (k : Nat) :
    stepIter G (k * P) s = s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, stepIter_add, ih, hP]

/-! ### Exact Displacements and Winding Numbers -/

/-- Single-step clockwise displacement of replica `v` from state `s`. -/
def replicaDelta {n : Nat} (s : State n) (v : Fin n) : Int :=
  let a := s.pos s.stone
  let b := s.pos (shiftPos s.stone s.dir)
  if v = a then dirSign s.dir
  else if v = b then -dirSign s.dir
  else 0

/-- Single-step clockwise displacement of the stone from state `s`. -/
def stoneDelta {n : Nat} (G : SimpleGraph n) (s : State n) : Int :=
  let a := s.pos s.stone
  let b := s.pos (shiftPos s.stone s.dir)
  if G.adj a b then 0 else dirSign s.dir

/-- Cumulative clockwise displacement of replica `v` over `t` steps starting at `s`. -/
def netReplica {n : Nat} (G : SimpleGraph n) (s : State n) : Nat → Fin n → Int
  | 0, _ => 0
  | t + 1, v => replicaDelta s v + netReplica G (refractStep G s) t v

/-- Cumulative clockwise displacement of the stone over `t` steps starting at `s`. -/
def netStone {n : Nat} (G : SimpleGraph n) (s : State n) : Nat → Int
  | 0 => 0
  | t + 1 => stoneDelta G s + netStone G (refractStep G s) t

@[simp] theorem netReplica_zero {n : Nat} (G : SimpleGraph n) (s : State n) (v : Fin n) :
    netReplica G s 0 v = 0 := rfl

@[simp] theorem netStone_zero {n : Nat} (G : SimpleGraph n) (s : State n) :
    netStone G s 0 = 0 := rfl

theorem netReplica_add {n : Nat} (G : SimpleGraph n) (s : State n) (a b : Nat) (v : Fin n) :
    netReplica G s (a + b) v = netReplica G s a v + netReplica G (stepIter G a s) b v := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [netReplica, stepIter_succ]
    rw [ih (refractStep G s)]
    omega

theorem netStone_add {n : Nat} (G : SimpleGraph n) (s : State n) (a b : Nat) :
    netStone G s (a + b) = netStone G s a + netStone G (stepIter G a s) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [netStone, stepIter_succ]
    rw [ih (refractStep G s)]
    omega

theorem netReplica_mul_period {n : Nat} (G : SimpleGraph n) {s : State n} {P : Nat}
    (hP : stepIter G P s = s) (k : Nat) (v : Fin n) :
    netReplica G s (k * P) v = (k : Int) * netReplica G s P v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, netReplica_add, ih, stepIter_mul_period G hP k]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem netStone_mul_period {n : Nat} (G : SimpleGraph n) {s : State n} {P : Nat}
    (hP : stepIter G P s = s) (k : Nat) :
    netStone G s (k * P) = (k : Int) * netStone G s P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, netStone_add, ih, stepIter_mul_period G hP k]
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem inv_refractStep_mod {n : Nat} (_hn : 2 ≤ n) (G : SimpleGraph n) (s : State n) (v : Fin n) :
    ((s.inv v : Int) + replicaDelta s v) % (n : Int) = (((refractStep G s).inv v).val : Int) := by
  have hinv_eq : (refractStep G s).inv v =
      State.swapVal s.inv (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) v := by
    unfold refractStep State.swapPositions
    dsimp only
    by_cases h : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true <;> simp [h]
  rw [hinv_eq]
  unfold replicaDelta State.swapVal
  dsimp only
  by_cases hva : v = s.pos s.stone
  · subst hva
    simp only [↓reduceIte, s.left_inv]
    exact shiftPos_mod_int s.stone s.dir
  · by_cases hvb : v = s.pos (shiftPos s.stone s.dir)
    · subst hvb
      simp only [hva, ↓reduceIte, s.left_inv]
      have h1 : -dirSign s.dir = dirSign (!s.dir) := by simp
      rw [h1, shiftPos_mod_int (shiftPos s.stone s.dir) (!s.dir), shiftPos_inv]
    · simp only [hva, hvb, ↓reduceIte, Int.add_zero]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (s.inv v).isLt)

theorem stone_refractStep_mod {n : Nat} (G : SimpleGraph n) (s : State n) :
    ((s.stone.val : Int) + stoneDelta G s) % (n : Int) = ((refractStep G s).stone.val : Int) := by
  unfold refractStep stoneDelta
  dsimp only
  by_cases hadj : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = true
  · simp only [hadj, ↓reduceIte, Int.add_zero]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr s.stone.isLt)
  · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
    exact shiftPos_mod_int s.stone s.dir

theorem inv_add_netReplica_mod {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) (s : State n)
    (t : Nat) (v : Fin n) :
    (((s.inv v).val : Int) + netReplica G s t v) % (n : Int) =
      (((stepIter G t s).inv v).val : Int) := by
  induction t generalizing s with
  | zero =>
    simp only [netReplica_zero, Int.add_zero, stepIter_zero]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (s.inv v).isLt)
  | succ t ih =>
    simp only [netReplica, stepIter_succ]
    rw [← Int.add_assoc, Int.add_emod, inv_refractStep_mod hn G s v]
    have hlt : (((refractStep G s).inv v).val : Int) % (n : Int) =
        (((refractStep G s).inv v).val : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ((refractStep G s).inv v).isLt)
    rw [← hlt, ← Int.add_emod]
    exact ih (refractStep G s)

theorem stone_add_netStone_mod {n : Nat} (G : SimpleGraph n) (s : State n) (t : Nat) :
    ((s.stone.val : Int) + netStone G s t) % (n : Int) = ((stepIter G t s).stone.val : Int) := by
  induction t generalizing s with
  | zero =>
    simp only [netStone_zero, Int.add_zero, stepIter_zero]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr s.stone.isLt)
  | succ t ih =>
    simp only [netStone, stepIter_succ]
    rw [← Int.add_assoc, Int.add_emod, stone_refractStep_mod G s]
    have hlt : ((refractStep G s).stone.val : Int) % (n : Int) =
        ((refractStep G s).stone.val : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (refractStep G s).stone.isLt)
    rw [← hlt, ← Int.add_emod]
    exact ih (refractStep G s)

private theorem dvd_of_add_emod_eq {n : Nat} {a d : Int} (ha0 : 0 ≤ a) (han : a < (n : Int))
    (h : (a + d) % (n : Int) = a) : (n : Int) ∣ d := by
  have hmod : (a + d % (n : Int)) % (n : Int) = a := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, h]
  have hn : 0 < (n : Int) := by omega
  have hr0 : 0 ≤ d % (n : Int) := Int.emod_nonneg d (by omega)
  have hrn : d % (n : Int) < (n : Int) := Int.emod_lt_of_pos d hn
  have hr_zero : d % (n : Int) = 0 := by
    by_cases hsum : a + d % (n : Int) < (n : Int)
    · rw [Int.emod_eq_of_lt (by omega) hsum] at hmod; omega
    · have h1 : (a + d % (n : Int)) % (n : Int) = a + d % (n : Int) - (n : Int) := by
        have h2 : a + d % (n : Int) = (n : Int) + (a + d % (n : Int) - (n : Int)) := by omega
        conv => lhs; rw [h2]
        rw [Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h1] at hmod; omega
  exact Int.dvd_of_emod_eq_zero hr_zero

theorem dvd_netReplica_of_period {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) {s : State n}
    {P : Nat} (hP : stepIter G P s = s) (v : Fin n) :
    (n : Int) ∣ netReplica G s P v := by
  have h := inv_add_netReplica_mod hn G s P v
  rw [hP] at h
  exact dvd_of_add_emod_eq (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (s.inv v).isLt) h

theorem dvd_netStone_of_period {n : Nat} (G : SimpleGraph n) {s : State n}
    {P : Nat} (hP : stepIter G P s = s) :
    (n : Int) ∣ netStone G s P := by
  have h := stone_add_netStone_mod G s P
  rw [hP] at h
  exact dvd_of_add_emod_eq (Int.natCast_nonneg _) (Int.ofNat_lt.mpr s.stone.isLt) h

/-- Vertex winding number `w_O(v) = netReplica(v) / n`. -/
def windingReplica {n : Nat} (G : SimpleGraph n) (s : State n) (P : Nat) (v : Fin n) : Int :=
  netReplica G s P v / (n : Int)

/-- Stone winding number `w_O(stone) = netStone / n`. -/
def windingStone {n : Nat} (G : SimpleGraph n) (s : State n) (P : Nat) : Int :=
  netStone G s P / (n : Int)

theorem mul_windingReplica_eq {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n) {s : State n}
    {P : Nat} (hP : stepIter G P s = s) (v : Fin n) :
    (n : Int) * windingReplica G s P v = netReplica G s P v :=
  Int.mul_ediv_cancel' (dvd_netReplica_of_period hn G hP v)

theorem mul_windingStone_eq {n : Nat} (G : SimpleGraph n) {s : State n}
    {P : Nat} (hP : stepIter G P s = s) :
    (n : Int) * windingStone G s P = netStone G s P :=
  Int.mul_ediv_cancel' (dvd_netStone_of_period G hP)

/-! ### Conservation of Total Winding -/

/-- Sum of an `Int`-valued function over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (c : Int) :
    sumFin (fun i : Fin n => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFin]
    cases a using Fin.cases with
    | zero =>
      have hrest : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then c else 0) =
          (fun _ => 0) := by
        funext i; simp [Fin.succ_ne_zero]
      rw [hrest, sumFin_zero]
      simp
    | succ a' =>
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ a'.succ :=
        Ne.symm (Fin.succ_ne_zero a')
      simp only [h0, ↓reduceIte, Int.zero_add]
      have hrest : (fun i : Fin n => if i.succ = a'.succ then c else 0) =
          (fun i : Fin n => if i = a' then c else 0) := by
        funext i; by_cases h : i = a' <;> simp [h, Fin.succ_inj]
      rw [hrest]
      exact ih a'

theorem sumFin_replicaDelta_eq_zero {n : Nat} (hn : 2 ≤ n) (s : State n) :
    sumFin (replicaDelta s) = 0 := by
  have hab : s.pos s.stone ≠ s.pos (shiftPos s.stone s.dir) := fun h =>
    shiftPos_ne_self hn s.stone s.dir (s.pos_inj h).symm
  have hsplit : replicaDelta s =
      fun v => (if v = s.pos s.stone then dirSign s.dir else 0) +
               (if v = s.pos (shiftPos s.stone s.dir) then -dirSign s.dir else 0) := by
    funext v
    unfold replicaDelta
    dsimp only
    by_cases hva : v = s.pos s.stone
    · subst hva; simp [hab]
    · by_cases hvb : v = s.pos (shiftPos s.stone s.dir)
      · subst hvb; simp [Ne.symm hab]
      · simp [hva, hvb]
  rw [hsplit, sumFin_add, sumFin_ite_eq, sumFin_ite_eq]
  omega

theorem sumFin_netReplica_eq_zero {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    (s : State n) (t : Nat) :
    sumFin (netReplica G s t) = 0 := by
  induction t generalizing s with
  | zero => exact sumFin_zero
  | succ t ih =>
    have hfun : netReplica G s (t + 1) =
        fun v => replicaDelta s v + netReplica G (refractStep G s) t v := rfl
    rw [hfun, sumFin_add, sumFin_replicaDelta_eq_zero hn s, ih (refractStep G s)]
    omega

theorem sumFin_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih, Int.mul_add]

theorem sumFin_windingReplica_eq_zero {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    {s : State n} {P : Nat} (hP : stepIter G P s = s) :
    sumFin (windingReplica G s P) = 0 := by
  have h := sumFin_netReplica_eq_zero hn G s P
  have hmul : (n : Int) * sumFin (windingReplica G s P) = 0 := by
    rw [← sumFin_mul]
    have hfun : (fun v => (n : Int) * windingReplica G s P v) = netReplica G s P := by
      funext v; exact mul_windingReplica_eq hn G hP v
    rw [hfun, h]
  have hn0 : (n : Int) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp hmul with h1 | h2
  · exact absurd h1 hn0
  · exact h2

/-! ### Finiteness and Periodicity of `Θ_G` -/

private def encodePrefix {n : Nat} (f : Fin n → Fin n) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => encodePrefix f k (Nat.le_of_succ_le hk) * n + (f ⟨k, hk⟩).val

private theorem encodePrefix_lt {n : Nat} (f : Fin n → Fin n) (k : Nat) (hk : k ≤ n) :
    encodePrefix f k hk < n ^ k := by
  induction k with
  | zero => simp [encodePrefix]
  | succ k ih =>
    simp only [encodePrefix, Nat.pow_succ]
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := (f ⟨k, hk⟩).isLt
    have h3 : (encodePrefix f k (Nat.le_of_succ_le hk) + 1) * n ≤ n ^ k * n :=
      Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

private theorem encodePrefix_inj {n : Nat} {f g : Fin n → Fin n} (k : Nat) (hk : k ≤ n)
    (h : encodePrefix f k hk = encodePrefix g k hk) :
    ∀ i : Fin n, i.val < k → f i = g i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [encodePrefix] at h
    have hf := (f ⟨k, hk⟩).isLt
    have hg := (g ⟨k, hk⟩).isLt
    have hn : 0 < n := Nat.zero_lt_of_lt hf
    have hmod : (f ⟨k, hk⟩).val = (g ⟨k, hk⟩).val := by
      have h1 := congrArg (· % n) h
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hg] at h1
      exact h1
    have hdiv : encodePrefix f k (Nat.le_of_succ_le hk) =
        encodePrefix g k (Nat.le_of_succ_le hk) := by
      have h1 : encodePrefix f k (Nat.le_of_succ_le hk) * n =
          encodePrefix g k (Nat.le_of_succ_le hk) * n := by omega
      exact Nat.eq_of_mul_eq_mul_right hn h1
    intro i hi
    by_cases hik : i.val = k
    · have : i = ⟨k, hk⟩ := Fin.ext hik
      subst this
      exact Fin.ext hmod
    · exact ih (Nat.le_of_succ_le hk) hdiv i (by omega)

private def encodeState {n : Nat} (s : State n) : Nat :=
  (encodePrefix s.pos n (Nat.le_refl n) * n + s.stone.val) * 2 + (if s.dir then 1 else 0)

private theorem encodeState_lt {n : Nat} (s : State n) :
    encodeState s < n ^ n * n * 2 := by
  unfold encodeState
  have h1 := encodePrefix_lt s.pos n (Nat.le_refl n)
  have h2 := s.stone.isLt
  have h3 : (encodePrefix s.pos n (Nat.le_refl n) + 1) * n ≤ n ^ n * n :=
    Nat.mul_le_mul_right n h1
  rw [Nat.add_mul, Nat.one_mul] at h3
  cases s.dir <;> simp <;> omega

private theorem encodeState_inj {n : Nat} {s₁ s₂ : State n}
    (h : encodeState s₁ = encodeState s₂) : s₁ = s₂ := by
  unfold encodeState at h
  have hdir : s₁.dir = s₂.dir := by
    cases h1 : s₁.dir <;> cases h2 : s₂.dir <;> simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at h
    · rfl
    · omega
    · omega
    · rfl
  have hmid : encodePrefix s₁.pos n (Nat.le_refl n) * n + s₁.stone.val =
      encodePrefix s₂.pos n (Nat.le_refl n) * n + s₂.stone.val := by
    rw [hdir] at h; omega
  have hs1 := s₁.stone.isLt
  have hs2 := s₂.stone.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hs1
  have hstone_val : s₁.stone.val = s₂.stone.val := by
    have h1 := congrArg (· % n) hmid
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at h1
    exact h1
  have hpref : encodePrefix s₁.pos n (Nat.le_refl n) =
      encodePrefix s₂.pos n (Nat.le_refl n) := by
    have h1 : encodePrefix s₁.pos n (Nat.le_refl n) * n =
        encodePrefix s₂.pos n (Nat.le_refl n) * n := by omega
    exact Nat.eq_of_mul_eq_mul_right hn h1
  apply State.ext
  · funext i
    exact encodePrefix_inj n (Nat.le_refl n) hpref i i.isLt
  · exact Fin.ext hstone_val
  · exact hdir

/-- Finite pigeonhole principle on `Nat`: `N + 1` values in `{0, …, N - 1}` have a collision. -/
private theorem nat_pigeonhole :
    ∀ (N : Nat) (f : Nat → Nat), (∀ i ≤ N, f i < N) → ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N
  induction N with
  | zero =>
    intro f hf
    exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ N ih =>
    intro f hf
    by_cases hex : ∃ i ≤ N, f i = N
    · rcases hex with ⟨i₀, hi₀, hfi₀⟩
      by_cases hex2 : ∃ j ≤ N + 1, j ≠ i₀ ∧ f j = N
      · rcases hex2 with ⟨j₀, hj₀, hne, hfj₀⟩
        by_cases hlt : i₀ < j₀
        · exact ⟨i₀, j₀, hlt, hj₀, by rw [hfi₀, hfj₀]⟩
        · exact ⟨j₀, i₀, by omega, by omega, by rw [hfj₀, hfi₀]⟩
      · -- Shift indices past `i₀` to omit `i₀`, giving a map `{0..N} → {0..N-1}`
        let g : Nat → Nat := fun k => if k < i₀ then f k else f (k + 1)
        have hg : ∀ k ≤ N, g k < N := by
          intro k hk
          dsimp only [g]
          split
          · next hlt =>
            have hlt' := hf k (by omega)
            have hne : f k ≠ N := fun heq => hex2 ⟨k, by omega, by omega, heq⟩
            omega
          · next hge =>
            have hlt' := hf (k + 1) (by omega)
            have hne : f (k + 1) ≠ N := fun heq => hex2 ⟨k + 1, by omega, by omega, heq⟩
            omega
        rcases ih g hg with ⟨a, b, hab, hb, hgab⟩
        dsimp only [g] at hgab
        split at hgab <;> split at hgab
        · exact ⟨a, b, hab, by omega, hgab⟩
        · exact ⟨a, b + 1, by omega, by omega, hgab⟩
        · omega
        · exact ⟨a + 1, b + 1, by omega, by omega, hgab⟩
    · -- No `i ≤ N` has `f i = N`, so `f` maps `{0..N} → {0..N-1}`
      have hf' : ∀ i ≤ N, f i < N := by
        intro i hi
        have hlt := hf i (by omega)
        have hne : f i ≠ N := fun heq => hex ⟨i, hi, heq⟩
        omega
      rcases ih f hf' with ⟨a, b, hab, hb, hfab⟩
      exact ⟨a, b, hab, by omega, hfab⟩

/-- Every state of `Θ_G` is periodic with a positive period. -/
theorem exists_period {n : Nat} (G : SimpleGraph n) (s : State n) :
    ∃ P : Nat, 0 < P ∧ stepIter G P s = s := by
  let N := n ^ n * n * 2
  have hlt : ∀ i ≤ N, encodeState (stepIter G i s) < N :=
    fun i _ => encodeState_lt (stepIter G i s)
  rcases nat_pigeonhole N (fun i => encodeState (stepIter G i s)) hlt with ⟨i, j, hij, _, heq⟩
  have hst : stepIter G i s = stepIter G j s := encodeState_inj heq
  have hj : j = (j - i) + i := by omega
  rw [hj, stepIter_add] at hst
  have hcancel : s = stepIter G (j - i) s := stepIter_inj G i hst
  exact ⟨j - i, by omega, hcancel.symm⟩

/-! ### Periods, Contractibility, Ensnaring, Expelling, and Revolutionary Graphs -/

/-- `P` is a positive period of `s` under `Θ_G`. -/
def IsPeriod {n : Nat} (G : SimpleGraph n) (s : State n) (P : Nat) : Prop :=
  0 < P ∧ stepIter G P s = s

/-- `P` is the minimal positive period (orbit size) of `s` under `Θ_G`. -/
def IsMinPeriod {n : Nat} (G : SimpleGraph n) (s : State n) (P : Nat) : Prop :=
  IsPeriod G s P ∧ ∀ Q : Nat, 0 < Q → Q < P → stepIter G Q s ≠ s

/-- An orbit (represented by state `s`) is contractible iff every vertex has zero winding number. -/
def IsContractible {n : Nat} (G : SimpleGraph n) (s : State n) : Prop :=
  ∀ P : Nat, IsPeriod G s P → ∀ v : Fin n, windingReplica G s P v = 0

/-- A graph `G` is ensnaring iff every orbit of `Θ_G` is contractible. -/
def IsEnsnaring {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ s : State n, IsContractible G s

/-- A graph `G` is expelling iff no orbit of `Θ_G` is contractible. -/
def IsExpelling {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ s : State n, ¬ IsContractible G s

/-- An ensnaring graph `G` is revolutionary iff some orbit has nonzero stone winding number. -/
def IsRevolutionary {n : Nat} (G : SimpleGraph n) : Prop :=
  IsEnsnaring G ∧ ∃ s : State n, ∃ P : Nat, IsPeriod G s P ∧ windingStone G s P ≠ 0

theorem isContractible_iff_of_period {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    {s : State n} {P : Nat} (hP : IsPeriod G s P) :
    IsContractible G s ↔ ∀ v : Fin n, netReplica G s P v = 0 := by
  constructor
  · intro hc v
    have hw := hc P hP v
    rw [← mul_windingReplica_eq hn G hP.2 v, hw, Int.mul_zero]
  · intro hnet Q hQ v
    have hPQ : netReplica G s (Q * P) v = (Q : Int) * netReplica G s P v :=
      netReplica_mul_period G hP.2 Q v
    have hQP : netReplica G s (P * Q) v = (P : Int) * netReplica G s Q v :=
      netReplica_mul_period G hQ.2 P v
    rw [Nat.mul_comm] at hPQ
    rw [hnet v, Int.mul_zero] at hPQ
    have hmul : (P : Int) * netReplica G s Q v = 0 := by rw [← hQP, hPQ]
    have hP0 : (P : Int) ≠ 0 := by have := hP.1; omega
    have hnetQ : netReplica G s Q v = 0 := by
      rcases Int.mul_eq_zero.mp hmul with h1 | h2
      · exact absurd h1 hP0
      · exact h2
    unfold windingReplica
    rw [hnetQ, Int.zero_ediv]

theorem not_isEnsnaring_of_period {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    (s : State n) (P : Nat) (hP : IsPeriod G s P) (v : Fin n)
    (hv : netReplica G s P v ≠ 0) : ¬ IsEnsnaring G := by
  intro hens
  have hc := (isContractible_iff_of_period hn G hP).mp (hens s) v
  exact hv hc

theorem netReplica_stepIter_period {n : Nat} (G : SimpleGraph n) {s : State n} {P : Nat}
    (hP : stepIter G P s = s) (t : Nat) (v : Fin n) :
    netReplica G (stepIter G t s) P v = netReplica G s P v := by
  have h1 := netReplica_add G s t P v
  have h2 := netReplica_add G s P t v
  rw [Nat.add_comm] at h1
  rw [hP] at h2
  omega

theorem netStone_stepIter_period {n : Nat} (G : SimpleGraph n) {s : State n} {P : Nat}
    (hP : stepIter G P s = s) (t : Nat) :
    netStone G (stepIter G t s) P = netStone G s P := by
  have h1 := netStone_add G s t P
  have h2 := netStone_add G s P t
  rw [Nat.add_comm] at h1
  rw [hP] at h2
  omega

theorem stepIter_period_shift {n : Nat} (G : SimpleGraph n) {s : State n} {P : Nat}
    (hP : stepIter G P s = s) (t : Nat) :
    stepIter G P (stepIter G t s) = stepIter G t s := by
  rw [← stepIter_add, Nat.add_comm, stepIter_add, hP]

theorem isContractible_stepIter_iff {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    (s : State n) (t : Nat) :
    IsContractible G (stepIter G t s) ↔ IsContractible G s := by
  rcases exists_period G s with ⟨P, hPpos, hPeq⟩
  have hP : IsPeriod G s P := ⟨hPpos, hPeq⟩
  have hPt : IsPeriod G (stepIter G t s) P := ⟨hPpos, stepIter_period_shift G hPeq t⟩
  rw [isContractible_iff_of_period hn G hPt, isContractible_iff_of_period hn G hP]
  constructor <;> intro h v
  · rw [← netReplica_stepIter_period G hPeq t v]; exact h v
  · rw [netReplica_stepIter_period G hPeq t v]; exact h v

theorem isMinPeriod_stepIter_iff {n : Nat} (G : SimpleGraph n) (s : State n) (t P : Nat) :
    IsMinPeriod G (stepIter G t s) P ↔ IsMinPeriod G s P := by
  unfold IsMinPeriod IsPeriod
  constructor
  · rintro ⟨⟨hPpos, hPeq⟩, hmin⟩
    refine ⟨⟨hPpos, ?_⟩, ?_⟩
    · rw [← stepIter_add, Nat.add_comm, stepIter_add] at hPeq
      exact stepIter_inj G t hPeq
    · intro Q hQpos hQlt hQeq
      exact hmin Q hQpos hQlt (stepIter_period_shift G hQeq t)
  · rintro ⟨⟨hPpos, hPeq⟩, hmin⟩
    refine ⟨⟨hPpos, stepIter_period_shift G hPeq t⟩, ?_⟩
    intro Q hQpos hQlt hQeq
    rw [← stepIter_add, Nat.add_comm, stepIter_add] at hQeq
    exact hmin Q hQpos hQlt (stepIter_inj G t hQeq)

/-! ### Three-Step Flipping Macro-Step Lemma -/

/-- Exact 3-step flipping macro-step: if `u → v` is a non-edge (`G.adj u v = false`) and
`w = s.pos (shiftPos (shiftPos s.stone s.dir) s.dir)` is adjacent to both `u` and `v`,
then `stepIter G 3 s` moves `w` back by `2` to `s.stone`, flips `u → v` to `v → u` at
`(p1, p2)`, keeps direction `s.dir`, moves the stone by `dirSign s.dir`, and moves `u, v`
by `+dirSign s.dir` and `w` by `-2 * dirSign s.dir`. -/
theorem flip_three_steps {n : Nat} (hn : 3 ≤ n) (G : SimpleGraph n) (s : State n)
    (huv : G.adj (s.pos s.stone) (s.pos (shiftPos s.stone s.dir)) = false)
    (huw : G.adj (s.pos s.stone) (s.pos (shiftPos (shiftPos s.stone s.dir) s.dir)) = true)
    (hvw : G.adj (s.pos (shiftPos s.stone s.dir))
                 (s.pos (shiftPos (shiftPos s.stone s.dir) s.dir)) = true) :
    let j := s.stone
    let d := s.dir
    let p1 := shiftPos j d
    let p2 := shiftPos p1 d
    let u := s.pos j
    let v := s.pos p1
    let w := s.pos p2
    (stepIter G 3 s).stone = p1 ∧
    (stepIter G 3 s).dir = d ∧
    (stepIter G 3 s).pos j = w ∧
    (stepIter G 3 s).pos p1 = v ∧
    (stepIter G 3 s).pos p2 = u ∧
    (∀ q : Fin n, q ≠ j → q ≠ p1 → q ≠ p2 → (stepIter G 3 s).pos q = s.pos q) ∧
    (∀ x : Fin n, netReplica G s 3 x =
      if x = u then 2 * dirSign d
      else if x = w then -2 * dirSign d
      else 0) ∧
    netStone G s 3 = dirSign d := by
  intro j d p1 p2 u v w
  have hjp1 : p1 ≠ j := shiftPos_ne_self (by omega) j d
  have hp1p2 : p2 ≠ p1 := shiftPos_ne_self (by omega) p1 d
  have hjp2 : p2 ≠ j := shiftPos_twice_ne_self hn j d
  have huv_ne : u ≠ v := fun heq => hjp1 (s.pos_inj heq).symm
  have huw_ne : u ≠ w := fun heq => hjp2 (s.pos_inj heq).symm
  have hvw_ne : v ≠ w := fun heq => hp1p2 (s.pos_inj heq).symm
  have hsh_nd : shiftPos p1 (!d) = j := shiftPos_inv j d
  -- Step 1 (window `u, v`)
  let s1 := refractStep G s
  have hs1_st : s1.stone = p1 := refractStep_stone_of_false G s huv
  have hs1_dir : s1.dir = d := refractStep_dir_of_false G s huv
  have hs1_pos : s1.pos = State.swapAt s.pos j p1 := refractStep_pos G s
  have hs1_j : s1.pos j = v := by rw [hs1_pos]; simp [State.swapAt, v]
  have hs1_p1 : s1.pos p1 = u := by rw [hs1_pos]; simp [State.swapAt, hjp1, u]
  have hs1_p2 : s1.pos p2 = w := by rw [hs1_pos]; simp [State.swapAt, hjp2, hp1p2, w]
  have hadj1 : G.adj (s1.pos s1.stone) (s1.pos (shiftPos s1.stone s1.dir)) = true := by
    rw [hs1_st, hs1_dir, show shiftPos p1 d = p2 from rfl, hs1_p1, hs1_p2]; exact huw
  -- Step 2 (refraction `u, w`)
  let s2 := refractStep G s1
  have hs2_st : s2.stone = p1 := by rw [refractStep_stone_of_true G s1 hadj1, hs1_st]
  have hs2_dir : s2.dir = !d := by rw [refractStep_dir_of_true G s1 hadj1, hs1_dir]
  have hs2_pos : s2.pos = State.swapAt s1.pos p1 p2 := by
    rw [refractStep_pos G s1, hs1_st, hs1_dir]
  have hs2_j : s2.pos j = v := by rw [hs2_pos]; simp [State.swapAt, Ne.symm hjp1, Ne.symm hjp2, hs1_j]
  have hs2_p1 : s2.pos p1 = w := by rw [hs2_pos]; simp [State.swapAt, hs1_p2]
  have hs2_p2 : s2.pos p2 = u := by rw [hs2_pos]; simp [State.swapAt, hp1p2, hs1_p1]
  have hadj2 : G.adj (s2.pos s2.stone) (s2.pos (shiftPos s2.stone s2.dir)) = true := by
    rw [hs2_st, hs2_dir, hsh_nd, hs2_p1, hs2_j, G.symm]; exact hvw
  -- Step 3 (refraction `w, v`)
  let s3 := refractStep G s2
  have hs3_eq : stepIter G 3 s = s3 := rfl
  have hs3_st : s3.stone = p1 := by rw [refractStep_stone_of_true G s2 hadj2, hs2_st]
  have hs3_dir : s3.dir = d := by rw [refractStep_dir_of_true G s2 hadj2, hs2_dir]; simp
  have hs3_pos : s3.pos = State.swapAt s2.pos p1 j := by
    rw [refractStep_pos G s2, hs2_st, hs2_dir, hsh_nd]
  have hs3_j : s3.pos j = w := by rw [hs3_pos]; simp [State.swapAt, Ne.symm hjp1, hs2_p1]
  have hs3_p1 : s3.pos p1 = v := by rw [hs3_pos]; simp [State.swapAt, hs2_j]
  have hs3_p2 : s3.pos p2 = u := by rw [hs3_pos]; simp [State.swapAt, hp1p2, hjp2, hs2_p2]
  refine ⟨hs3_st, hs3_dir, hs3_j, hs3_p1, hs3_p2, ?_, ?_, ?_⟩
  · intro q h0 h1 h2
    rw [hs3_eq, hs3_pos, hs2_pos, hs1_pos]
    simp [State.swapAt, h0, h1, h2]
  · intro x
    have hexp : netReplica G s 3 x = replicaDelta s x + replicaDelta s1 x + replicaDelta s2 x := by
      simp only [netReplica, s1, s2]; omega
    rw [hexp]
    have hd0 : replicaDelta s x =
        if x = u then dirSign d else if x = v then -dirSign d else 0 := rfl
    have hd1 : replicaDelta s1 x =
        if x = u then dirSign d else if x = w then -dirSign d else 0 := by
      unfold replicaDelta; rw [hs1_st, hs1_dir, show shiftPos p1 d = p2 from rfl, hs1_p1, hs1_p2]
    have hd2 : replicaDelta s2 x =
        if x = w then -dirSign d else if x = v then dirSign d else 0 := by
      unfold replicaDelta; rw [hs2_st, hs2_dir, hsh_nd, hs2_p1, hs2_j, dirSign_not]; simp
    rw [hd0, hd1, hd2]
    by_cases hxu : x = u
    · subst hxu; simp [huv_ne, huw_ne]; omega
    · by_cases hxv : x = v
      · subst hxv; simp [hxu, hvw_ne]; omega
      · by_cases hxw : x = w
        · subst hxw; simp [hxu, hxv]; omega
        · simp [hxu, hxv, hxw]
  · have hexp : netStone G s 3 = stoneDelta G s + stoneDelta G s1 + stoneDelta G s2 := by
      simp only [netStone, s1, s2]; omega
    rw [hexp]
    have hst0 : stoneDelta G s = dirSign d := by unfold stoneDelta; simp [huv, d]
    have hst1 : stoneDelta G s1 = 0 := by unfold stoneDelta; simp [hadj1]
    have hst2 : stoneDelta G s2 = 0 := by unfold stoneDelta; simp [hadj2]
    rw [hst0, hst1, hst2]; omega

end Billiards.ToricRefraction
