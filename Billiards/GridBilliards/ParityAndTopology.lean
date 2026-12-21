/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.GridBilliards.Defs

/-!
# Grid-Polygon Billiards: Theorem 1 (Parity & Winding) & Theorem 2 (Dual-Betti Bound)

Zero-dependency Lean 4 (`v4.23.0`) proofs of:
1. **Theorem 1 (Exact Parity & Winding Identities — Both Grids, Arbitrary $h \ge 0$):**
   - $\mathcal{G}_4$ (square grid):
     - `sq_parity_law`: `c(P) ≡ A + I ≡ A + L/2 (mod 2)` (`2 ∣ L`).
     - `sq_cycle_winding_and_len`: every cycle `γ` has `b(γ) - w(γ) = 4 * rot(γ)`,
       even length `≥ 4`, and every 4-cycle is purely monochromatic (`(4, 0)` or `(0, 4)`).
     - `sq_total_winding`: `∑_γ rot(γ) = A_B - A_W`.
   - $\mathcal{G}_3$ (triangular grid):
     - `tri_parity_law`: `c(P) ≡ A + I ≡ (A - L)/2 (mod 2)` (`A ≡ L (mod 2)`).
     - `tri_cycle_min_len`: every cycle `γ` has length `≥ 3`.
   - **Corollary 1.1 (Parity Obstruction to Ergodicity):**
     - `sq_ergodic_parity_obstruction` and `tri_ergodic_parity_obstruction`.
2. **Theorem 2 (Sharp Dual-Betti Topological Upper Bound — Both Grids, Arbitrary $h \ge 0$):**
   - Spanning-tree / connected-component proof that every connected grid assembly satisfies
     `c(P) ≤ I - A + 2`, i.e., `2c + L ≤ 2A + 4` in $\mathcal{G}_4$ (`sq_dual_betti_bound`)
     and `2c + L ≤ A + 4` in $\mathcal{G}_3$ (`tri_dual_betti_bound`), together with the
     Euler relation `I - A + 1 = V_int + h - p` and `c(P) ≤ 1 + V_int + h - p`.
-/

namespace Billiards.GridBilliards

/-! ## Section 1: Unglued Base Cases (`glued = []`) -/

namespace SqAssembly

/-- Single-cell cycle for an unglued square `c`. -/
def unitCycle (c : SqCell) : List SqPane :=
  if sqIsBlack c then [(c, 0), (c, 3), (c, 2), (c, 1)]
  else [(c, 0), (c, 1), (c, 2), (c, 3)]

/-- When no edges are glued (`P.glued = []`), each unit square forms one 4-cycle,
    so `P.cycleCount = P.area`. -/
theorem cycleCount_unglued (P : SqAssembly) (hgl : P.glued = []) :
    P.cycleCount = P.area := by
  have hray : ∀ p : SqPane, P.sqRay p = sqCellExit p := by
    intro p
    unfold sqRay
    cases hlen : P.cells.length with
    | zero => rfl
    | succ n => simp [sqRayTraceAux, hgl]
  let Cs := P.cells.map unitCycle
  have hdecomp : FinPerm.IsCycleDecomp P.billiardPerm Cs := by
    refine ⟨?_, ?_, ?_⟩
    · intro cyc hcyc
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcyc
      unfold unitCycle
      cases hb : sqIsBlack c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · intro x hx
          simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hgl, List.not_mem_nil, not_false_eq_true, and_true]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact hc
        · simp only [FinPerm.IsChain, billiardPerm, FinPerm.ofLeftInv, hray, sqCellExit, hb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, trivial⟩
        · intro _
          simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons,
            billiardPerm, FinPerm.ofLeftInv, hray, sqCellExit, hb, Bool.false_eq_true, ↓reduceIte]
          rfl
      · simp only [↓reduceIte]
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · intro x hx
          simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hgl, List.not_mem_nil, not_false_eq_true, and_true]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact hc
        · simp only [FinPerm.IsChain, billiardPerm, FinPerm.ofLeftInv, hray, sqCellExit, hb, ↓reduceIte]
          refine ⟨rfl, rfl, rfl, trivial⟩
        · intro _
          simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons,
            billiardPerm, FinPerm.ofLeftInv, hray, sqCellExit, hb, ↓reduceIte]
          rfl
    · intro x
      simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hgl, List.not_mem_nil, not_false_eq_true, and_true]
      constructor
      · intro hxcell
        refine ⟨unitCycle x.1, List.mem_map.mpr ⟨x.1, hxcell, rfl⟩, ?_⟩
        rcases x with ⟨c, ⟨d, hd⟩⟩
        unfold unitCycle
        cases sqIsBlack c <;>
          (match d, hd with | 0, _ => simp | 1, _ => simp | 2, _ => simp | 3, _ => simp)
      · rintro ⟨cyc, hcyc, hx⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcyc
        unfold unitCycle at hx
        cases hb : sqIsBlack c <;>
          (simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx;
           rcases hx with rfl | rfl | rfl | rfl <;> exact hc)
    · have hpw : ∀ (cs : List SqCell), cs.Nodup →
          (cs.map unitCycle).Pairwise (fun c₁ c₂ => ∀ x, x ∈ c₁ → x ∉ c₂) := by
        intro cs
        induction cs with
        | nil => intro _; exact List.Pairwise.nil
        | cons c rest ih =>
          intro hnd
          obtain ⟨hc, hrest⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, ih hrest⟩
          intro cyc hcyc x hx1 hx2
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcyc
          have hcell1 : x.1 = c := by
            unfold unitCycle at hx1
            cases hb : sqIsBlack c <;>
              (simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx1;
               rcases hx1 with rfl | rfl | rfl | rfl <;> rfl)
          have hcell2 : x.1 = c' := by
            unfold unitCycle at hx2
            cases hb : sqIsBlack c' <;>
              (simp only [hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx2;
               rcases hx2 with rfl | rfl | rfl | rfl <;> rfl)
          rw [hcell1] at hcell2
          exact hc (hcell2 ▸ hc')
      exact hpw P.cells P.cells_nodup
  have hlen := FinPerm.cycleCount_eq_of_isCycleDecomp hdecomp
  simp only [Cs, List.length_map] at hlen
  exact hlen.symm

end SqAssembly

namespace TriAssembly

/-- Single-cell cycle for an unglued triangle `c`. -/
def unitCycle (c : TriCell) : List TriPane :=
  if c.2.2 = false then [(c, 0), (c, 1), (c, 2)]
  else [(c, 0), (c, 2), (c, 1)]

/-- When no edges are glued (`P.glued = []`), each unit triangle forms one 3-cycle,
    so `P.cycleCount = P.area`. -/
theorem cycleCount_unglued (P : TriAssembly) (hgl : P.glued = []) :
    P.cycleCount = P.area := by
  have hray : ∀ p : TriPane, P.triRay p = triCellExit p := by
    intro p
    unfold triRay
    cases hlen : P.cells.length with
    | zero => rfl
    | succ n => simp [triRayTraceAux, hgl]
  let Cs := P.cells.map unitCycle
  have hdecomp : FinPerm.IsCycleDecomp P.billiardPerm Cs := by
    refine ⟨?_, ?_, ?_⟩
    · intro cyc hcyc
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcyc
      rcases c with ⟨i, j, t⟩
      unfold unitCycle
      cases t
      · simp only [↓reduceIte]
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · intro x hx
          simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hgl, List.not_mem_nil, not_false_eq_true, and_true]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact hc
        · simp only [FinPerm.IsChain, billiardPerm, FinPerm.ofLeftInv, hray, triCellExit, ↓reduceIte]
          simp
        · intro _
          simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons,
            billiardPerm, FinPerm.ofLeftInv, hray, triCellExit, ↓reduceIte]
          simp
      · simp only [Bool.true_eq_false, ↓reduceIte]
        refine ⟨by simp, by simp, ?_, ?_, ?_⟩
        · intro x hx
          simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hgl, List.not_mem_nil, not_false_eq_true, and_true]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> exact hc
        · simp only [FinPerm.IsChain, billiardPerm, FinPerm.ofLeftInv, hray, triCellExit, Bool.true_eq_false, ↓reduceIte]
          simp
        · intro _
          simp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons,
            billiardPerm, FinPerm.ofLeftInv, hray, triCellExit, Bool.true_eq_false, ↓reduceIte]
          simp
    · intro x
      simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hgl, List.not_mem_nil, not_false_eq_true, and_true]
      constructor
      · intro hxcell
        refine ⟨unitCycle x.1, List.mem_map.mpr ⟨x.1, hxcell, rfl⟩, ?_⟩
        rcases x with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
        unfold unitCycle
        cases t <;> (match d, hd with | 0, _ => simp | 1, _ => simp | 2, _ => simp)
      · rintro ⟨cyc, hcyc, hx⟩
        obtain ⟨⟨i, j, t⟩, hc, rfl⟩ := List.mem_map.mp hcyc
        unfold unitCycle at hx
        cases t <;>
          (simp only [Bool.true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx;
           rcases hx with rfl | rfl | rfl <;> exact hc)
    · have hpw : ∀ (cs : List TriCell), cs.Nodup →
          (cs.map unitCycle).Pairwise (fun c₁ c₂ => ∀ x, x ∈ c₁ → x ∉ c₂) := by
        intro cs
        induction cs with
        | nil => intro _; exact List.Pairwise.nil
        | cons c rest ih =>
          intro hnd
          obtain ⟨hc, hrest⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, ih hrest⟩
          intro cyc hcyc x hx1 hx2
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hcyc
          have hcell1 : x.1 = c := by
            unfold unitCycle at hx1
            cases ht : c.2.2 <;>
              (simp only [ht, Bool.true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx1;
               rcases hx1 with rfl | rfl | rfl <;> rfl)
          have hcell2 : x.1 = c' := by
            unfold unitCycle at hx2
            cases ht : c'.2.2 <;>
              (simp only [ht, Bool.true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx2;
               rcases hx2 with rfl | rfl | rfl <;> rfl)
          rw [hcell1] at hcell2
          exact hc (hcell2 ▸ hc')
      exact hpw P.cells P.cells_nodup
  have hlen := FinPerm.cycleCount_eq_of_isCycleDecomp hdecomp
  simp only [Cs, List.length_map] at hlen
  exact hlen.symm

end TriAssembly

/-! ## Section 2: Theorem 1 — Exact Parity & Winding Identities (Both Grids, Arbitrary $h \ge 0$) -/

/-- **Theorem 1 (Square-Grid Exact Parity Law):**
    For every finite square-grid assembly `P` (arbitrary holes `h ≥ 0`, connected or disconnected),
    `c(P) ≡ A + I ≡ A + L/2 (mod 2)` and `2 ∣ L`. -/
theorem sq_parity_law (P : SqAssembly) :
    P.perim % 2 = 0 ∧
    P.cycleCount % 2 = (P.area + P.internal) % 2 ∧
    P.cycleCount % 2 = (P.area + P.perim / 2) % 2 := by
  have hmain : ∀ (gl : List SqEdge) (hnd : gl.Nodup)
      (hval : ∀ e ∈ gl, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells),
      (SqAssembly.mk P.cells P.cells_nodup gl hnd hval).cycleCount % 2 =
        (P.cells.length + gl.length) % 2 := by
    intro gl
    induction gl with
    | nil =>
      intro hnd hval
      rw [SqAssembly.cycleCount_unglued _ rfl]
      simp [SqAssembly.area]
    | cons e rest ih =>
      intro hnd hval
      obtain ⟨he, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hrest_val : ∀ e' ∈ rest, e'.pane1.1 ∈ P.cells ∧ e'.pane2.1 ∈ P.cells :=
        fun e' he' => hval e' (List.mem_cons_of_mem e he')
      obtain ⟨h1, h2⟩ := hval e List.mem_cons_self
      let P' : SqAssembly := ⟨P.cells, P.cells_nodup, rest, hrest_nd, hrest_val⟩
      have hpm := P'.cycleCount_glueEdge_pm_one e he h1 h2
      have hih := ih hrest_nd hrest_val
      have hsame : (SqAssembly.mk P.cells P.cells_nodup (e :: rest) hnd hval).cycleCount =
          (P'.glueEdge e he h1 h2).cycleCount := rfl
      rw [hsame]
      simp only [List.length_cons]
      dsimp only [P'] at hpm ⊢
      rcases hpm with h | h <;> omega
  have h1 : P.cycleCount % 2 = (P.area + P.internal) % 2 := hmain P.glued P.glued_nodup P.glued_valid
  have hperim := P.four_area_eq_two_internal_add_perim
  refine ⟨by omega, h1, by omega⟩

/-- **Corollary 1.1 ($\mathcal{G}_4$ Parity Obstruction to Ergodicity):**
    A square-grid assembly can be ergodic (`c(P) = 1`) only if `A + L/2` is odd. -/
theorem sq_ergodic_parity_obstruction (P : SqAssembly) (herg : P.cycleCount = 1) :
    (P.area + P.perim / 2) % 2 = 1 := by
  have h := (sq_parity_law P).2.2
  omega

/-- Number of black / white boundary panes in a square-grid cycle `γ`. -/
def sqCycleBlack (γ : List SqPane) : Nat := (γ.filter (fun p => sqIsBlack p.1)).length
def sqCycleWhite (γ : List SqPane) : Nat := (γ.filter (fun p => !sqIsBlack p.1)).length

/-- Turning number (rotation index) `rot(γ) = (b(γ) - w(γ)) / 4 ∈ ℤ` of a cycle in $\mathcal{G}_4$. -/
def sqCycleRot (γ : List SqPane) : Int :=
  ((sqCycleBlack γ : Int) - (sqCycleWhite γ : Int)) / 4

/-- Reflection direction turn at `P.sqRay p`:
    `sqEnterDir (P.sqRay p) ≡ sqEnterDir p + (if black then 1 else -1) (mod 4)`. -/
theorem sqRay_enterDir_step (P : SqAssembly) (p : SqPane) :
    (sqEnterDir (P.sqRay p)).val =
      if sqIsBlack (P.sqRay p).1 then ((sqEnterDir p).val + 1) % 4
      else ((sqEnterDir p).val + 3) % 4 := by
  have hdir := (P.sqRay_mid2 p).2.2
  have href := sqEnterDir_reflect (sqCellEnter (P.sqRay p))
  rw [sqCellExit_enter, hdir] at href
  have hcell : (sqCellEnter (P.sqRay p)).1 = (P.sqRay p).1 := by
    unfold sqCellEnter; cases sqIsBlack (P.sqRay p).1 <;> rfl
  rw [hcell] at href
  exact href

/-- Sum of turning increments along a chain in $\mathcal{G}_4$ tracks `sqEnterDir` mod 4. -/
private theorem sqChain_dir_mod4 (P : SqAssembly) :
    ∀ (xs : List SqPane) (hne : xs ≠ []),
      FinPerm.IsChain P.sqRay xs →
      ((sqEnterDir (xs.getLast hne)).val : Int) % 4 =
        ((sqEnterDir (xs.head hne)).val +
          (sqCycleBlack xs.tail : Int) - (sqCycleWhite xs.tail : Int)) % 4 := by
  intro xs
  induction xs with
  | nil => intro hne; exact absurd rfl hne
  | cons a t ih =>
    intro _ hch
    cases t with
    | nil =>
      simp [sqCycleBlack, sqCycleWhite]
    | cons b s =>
      have hih := ih (by simp) hch.2
      have hstep := sqRay_enterDir_step P a
      rw [hch.1] at hstep
      have hlast : (a :: b :: s).getLast (by simp) = (b :: s).getLast (by simp) := rfl
      rw [hlast, hih]
      simp only [List.head_cons, List.tail_cons, sqCycleBlack, sqCycleWhite]
      have ha_lt : (sqEnterDir a).val < 4 := (sqEnterDir a).isLt
      cases hb : sqIsBlack b.1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep
        simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons]
        rw [hstep]
        have hcast : ((((sqEnterDir a).val + 3) % 4 : Nat) : Int) = (((sqEnterDir a).val : Int) + 3) % 4 := by omega
        rw [hcast]; omega
      · simp only [hb, ↓reduceIte] at hstep
        simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons]
        rw [hstep]
        have hcast : ((((sqEnterDir a).val + 1) % 4 : Nat) : Int) = (((sqEnterDir a).val : Int) + 1) % 4 := by omega
        rw [hcast]; omega

/-- **Theorem 1 ($\mathcal{G}_4$ Winding, Even Length ≥ 4, & Monochromatic 4-Cycles):**
    Every billiard cycle `γ` of `P : SqAssembly` satisfies:
    1. `b(γ) - w(γ) = 4 * rot(γ)` (divisible by 4),
    2. `γ.length` is even and `γ.length ≥ 4`,
    3. If `γ.length = 4`, then `γ` is purely monochromatic: `(b, w) = (4, 0)` or `(0, 4)`. -/
theorem sq_cycle_winding_and_len (P : SqAssembly) {γ : List SqPane}
    (hγ : FinPerm.IsCycle P.billiardPerm γ) :
    (sqCycleBlack γ : Int) - (sqCycleWhite γ : Int) = 4 * sqCycleRot γ ∧
    γ.length % 2 = 0 ∧
    4 ≤ γ.length ∧
    (γ.length = 4 → (sqCycleBlack γ = 4 ∧ sqCycleWhite γ = 0) ∨
                    (sqCycleBlack γ = 0 ∧ sqCycleWhite γ = 4)) := by
  have hbw_sum : ∀ l : List SqPane, sqCycleBlack l + sqCycleWhite l = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      unfold sqCycleBlack sqCycleWhite at ih ⊢
      cases h : sqIsBlack p.1 <;> simp [h] <;> omega
  have hmod4 : ((sqCycleBlack γ : Int) - (sqCycleWhite γ : Int)) % 4 = 0 := by
    have hch := sqChain_dir_mod4 P γ hγ.ne_nil hγ.chain
    have hwr := hγ.wrap hγ.ne_nil
    have hstep := sqRay_enterDir_step P (γ.getLast hγ.ne_nil)
    change P.sqRay (γ.getLast hγ.ne_nil) = γ.head hγ.ne_nil at hwr
    rw [hwr] at hstep
    cases hγEq : γ with
    | nil => exact absurd hγEq hγ.ne_nil
    | cons a t =>
      simp only [hγEq, List.head_cons, List.tail_cons] at hch hstep
      have hbw_cons : (sqCycleBlack (a :: t) : Int) - (sqCycleWhite (a :: t) : Int) =
          (if sqIsBlack a.1 then 1 else -1) + ((sqCycleBlack t : Int) - (sqCycleWhite t : Int)) := by
        unfold sqCycleBlack sqCycleWhite
        cases hb : sqIsBlack a.1 <;> simp [hb] <;> omega
      rw [hbw_cons]
      cases hb : sqIsBlack a.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstep ⊢ <;> omega
  have hrot : (sqCycleBlack γ : Int) - (sqCycleWhite γ : Int) = 4 * sqCycleRot γ := by
    unfold sqCycleRot; omega
  have heven : γ.length % 2 = 0 := by
    have hs := hbw_sum γ; omega
  have hne0 : γ.length ≠ 0 := fun h => hγ.ne_nil (List.eq_nil_of_length_eq_zero h)
  -- Helper: two orthogonal/equal diagonal vectors with positive integer weights can't cancel.
  have hno2 : γ.length ≠ 2 := by
    intro hlen2
    cases γ with
    | nil => simp at hlen2
    | cons p₀ rest =>
      cases rest with
      | nil => simp at hlen2
      | cons p₁ rest' =>
        cases rest' with
        | cons _ _ => simp at hlen2
        | nil =>
          have h01 : P.sqRay p₀ = p₁ := hγ.chain.1
          have h10 : P.sqRay p₁ = p₀ := hγ.wrap (by simp)
          have hp₀ : p₀ ∈ P.bdryPanes := hγ.subset p₀ (by simp)
          have hp₁ : p₁ ∈ P.bdryPanes := hγ.subset p₁ (by simp)
          have hk₀ := (P.sqRay_steps_le hp₀).1
          have hk₁ := (P.sqRay_steps_le hp₁).1
          obtain ⟨hx₀, hy₀, _⟩ := P.sqRay_mid2 p₀
          obtain ⟨hx₁, hy₁, _⟩ := P.sqRay_mid2 p₁
          rw [h01] at hx₀ hy₀
          rw [h10] at hx₁ hy₁
          have hdir1 := sqRay_enterDir_step P p₀
          rw [h01] at hdir1
          have hsumx : (P.sqRaySteps p₀ : Int) * (sqDirVec (sqEnterDir p₀)).1 +
                       (P.sqRaySteps p₁ : Int) * (sqDirVec (sqEnterDir p₁)).1 = 0 := by omega
          have hsumy : (P.sqRaySteps p₀ : Int) * (sqDirVec (sqEnterDir p₀)).2 +
                       (P.sqRaySteps p₁ : Int) * (sqDirVec (sqEnterDir p₁)).2 = 0 := by omega
          cases hd0 : sqEnterDir p₀ with
          | mk d0 hlt0 =>
            cases hd1 : sqEnterDir p₁ with
            | mk d1 hlt1 =>
              rw [hd0, hd1] at hdir1 hsumx hsumy
              cases hb : sqIsBlack p₁.1 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hdir1 <;>
                (match d0, hlt0, d1, hlt1 with
                 | 0, _, 1, _ | 0, _, 3, _ | 1, _, 2, _ | 1, _, 0, _
                 | 2, _, 3, _ | 2, _, 1, _ | 3, _, 0, _ | 3, _, 2, _ =>
                   simp [sqDirVec] at hsumx hsumy; omega
                 | 0, _, 0, _ | 0, _, 2, _ | 1, _, 1, _ | 1, _, 3, _
                 | 2, _, 2, _ | 2, _, 0, _ | 3, _, 3, _ | 3, _, 1, _ =>
                   simp at hdir1)
  have hge4 : 4 ≤ γ.length := by omega
  -- Monochromatic 4-cycles: rule out `(b, w) = (2, 2)`.
  have hmono4 : γ.length = 4 → (sqCycleBlack γ = 4 ∧ sqCycleWhite γ = 0) ∨
      (sqCycleBlack γ = 0 ∧ sqCycleWhite γ = 4) := by
    intro hlen4
    have hs := hbw_sum γ
    -- Since `b + w = 4` and `(b - w) % 4 = 0`, either `(4, 0)`, `(0, 4)`, or `(2, 2)`.
    by_cases h40 : sqCycleBlack γ = 4
    · exact Or.inl ⟨h40, by omega⟩
    · by_cases h04 : sqCycleBlack γ = 0
      · exact Or.inr ⟨h04, by omega⟩
      · exfalso
        have h22 : sqCycleBlack γ = 2 ∧ sqCycleWhite γ = 2 := by omega
        -- Unpack the 4 elements `[p₀, p₁, p₂, p₃]`
        rcases γ with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, _ | _⟩⟩⟩⟩ <;> try (simp at hlen4)
        have h01 : P.sqRay p₀ = p₁ := hγ.chain.1
        have h12 : P.sqRay p₁ = p₂ := hγ.chain.2.1
        have h23 : P.sqRay p₂ = p₃ := hγ.chain.2.2.1
        have h30 : P.sqRay p₃ = p₀ := hγ.wrap (by simp)
        have hk₀ := (P.sqRay_steps_le (hγ.subset p₀ (by simp))).1
        have hk₁ := (P.sqRay_steps_le (hγ.subset p₁ (by simp))).1
        have hk₂ := (P.sqRay_steps_le (hγ.subset p₂ (by simp))).1
        have hk₃ := (P.sqRay_steps_le (hγ.subset p₃ (by simp))).1
        obtain ⟨hx₀, hy₀, _⟩ := P.sqRay_mid2 p₀
        obtain ⟨hx₁, hy₁, _⟩ := P.sqRay_mid2 p₁
        obtain ⟨hx₂, hy₂, _⟩ := P.sqRay_mid2 p₂
        obtain ⟨hx₃, hy₃, _⟩ := P.sqRay_mid2 p₃
        rw [h01] at hx₀ hy₀; rw [h12] at hx₁ hy₁; rw [h23] at hx₂ hy₂; rw [h30] at hx₃ hy₃
        have hd1 := sqRay_enterDir_step P p₀; rw [h01] at hd1
        have hd2 := sqRay_enterDir_step P p₁; rw [h12] at hd2
        have hd3 := sqRay_enterDir_step P p₂; rw [h23] at hd3
        have hd0 := sqRay_enterDir_step P p₃; rw [h30] at hd0
        have hsumx : (P.sqRaySteps p₀ : Int) * (sqDirVec (sqEnterDir p₀)).1 +
                     (P.sqRaySteps p₁ : Int) * (sqDirVec (sqEnterDir p₁)).1 +
                     (P.sqRaySteps p₂ : Int) * (sqDirVec (sqEnterDir p₂)).1 +
                     (P.sqRaySteps p₃ : Int) * (sqDirVec (sqEnterDir p₃)).1 = 0 := by omega
        have hsumy : (P.sqRaySteps p₀ : Int) * (sqDirVec (sqEnterDir p₀)).2 +
                     (P.sqRaySteps p₁ : Int) * (sqDirVec (sqEnterDir p₁)).2 +
                     (P.sqRaySteps p₂ : Int) * (sqDirVec (sqEnterDir p₂)).2 +
                     (P.sqRaySteps p₃ : Int) * (sqDirVec (sqEnterDir p₃)).2 = 0 := by omega
        -- Express `(v₁, v₂, v₃)` purely in terms of `(v₀, b₁, b₂, b₃)` and check the 6 `(2,2)` patterns!
        have hbcount := h22.1
        unfold sqCycleBlack at hbcount
        -- Case split on the 4 booleans `b₀, b₁, b₂, b₃` and the starting direction `d₀ ∈ Fin 4`!
        have hvec : ∀ (k0 k1 k2 k3 : Nat) (v0 v1 v2 v3 : Fin 4) (b0 b1 b2 b3 : Bool),
            1 ≤ k0 → 1 ≤ k1 → 1 ≤ k2 → 1 ≤ k3 →
            v1.val = (if b1 then (v0.val + 1) % 4 else (v0.val + 3) % 4) →
            v2.val = (if b2 then (v1.val + 1) % 4 else (v1.val + 3) % 4) →
            v3.val = (if b3 then (v2.val + 1) % 4 else (v2.val + 3) % 4) →
            (if b0 then 1 else 0) + (if b1 then 1 else 0) +
              (if b2 then 1 else 0) + (if b3 then 1 else 0) = 2 →
            (k0 : Int) * (sqDirVec v0).1 + (k1 : Int) * (sqDirVec v1).1 +
              (k2 : Int) * (sqDirVec v2).1 + (k3 : Int) * (sqDirVec v3).1 = 0 →
            (k0 : Int) * (sqDirVec v0).2 + (k1 : Int) * (sqDirVec v1).2 +
              (k2 : Int) * (sqDirVec v2).2 + (k3 : Int) * (sqDirVec v3).2 = 0 →
            False := by
          intro k0 k1 k2 k3 ⟨v0, hv0⟩ ⟨v1, hv1⟩ ⟨v2, hv2⟩ ⟨v3, hv3⟩ b0 b1 b2 b3
            hk0 hk1 hk2 hk3 heq1 heq2 heq3 hcnt hsx hsy
          -- Notice `v1, v2, v3` are uniquely determined by `v0, b1, b2, b3`!
          have hfin : ∀ (u : Fin 4), u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := fun ⟨u, hu⟩ => by omega
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcnt heq1 heq2 heq3 <;>
            try omega
          -- Only the 6 cases with exactly two `true`s remain!
          all_goals
            (rcases (by omega : v0 = 0 ∨ v0 = 1 ∨ v0 = 2 ∨ v0 = 3) with rfl | rfl | rfl | rfl <;>
             (simp only [Nat.reduceAdd, Nat.reduceMod] at heq1; subst heq1;
              simp only [Nat.reduceAdd, Nat.reduceMod] at heq2; subst heq2;
              simp only [Nat.reduceAdd, Nat.reduceMod] at heq3; subst heq3;
              simp [sqDirVec] at hsx hsy; omega))
        apply hvec (P.sqRaySteps p₀) (P.sqRaySteps p₁) (P.sqRaySteps p₂) (P.sqRaySteps p₃)
          (sqEnterDir p₀) (sqEnterDir p₁) (sqEnterDir p₂) (sqEnterDir p₃)
          (sqIsBlack p₀.1) (sqIsBlack p₁.1) (sqIsBlack p₂.1) (sqIsBlack p₃.1)
          hk₀ hk₁ hk₂ hk₃ hd1 hd2 hd3 _ hsumx hsumy
        cases hb0 : sqIsBlack p₀.1 <;> cases hb1 : sqIsBlack p₁.1 <;>
          cases hb2 : sqIsBlack p₂.1 <;> cases hb3 : sqIsBlack p₃.1 <;>
          simp [hb0, hb1, hb2, hb3] at hbcount ⊢
  exact ⟨hrot, heven, hge4, hmono4⟩

/-- **Theorem 1 ($\mathcal{G}_4$ Total Winding Identity):**
    The sum of turning numbers over all billiard cycles equals the checkerboard imbalance:
    `∑_γ rot(γ) = A_B - A_W`. -/
theorem sq_total_winding (P : SqAssembly) :
    ((FinPerm.cycleDecomp P.billiardPerm).map sqCycleRot).sum =
      (P.blackArea : Int) - (P.whiteArea : Int) := by
  -- Step 1: `4 * ∑ rot(γ) = ∑ (b(γ) - w(γ))`.
  have hCs := FinPerm.cycleDecomp_isCycleDecomp P.billiardPerm
  have h4sum : 4 * ((FinPerm.cycleDecomp P.billiardPerm).map sqCycleRot).sum =
      (((FinPerm.cycleDecomp P.billiardPerm).flatten.filter (fun p => sqIsBlack p.1)).length : Int) -
      (((FinPerm.cycleDecomp P.billiardPerm).flatten.filter (fun p => !sqIsBlack p.1)).length : Int) := by
    have haux : ∀ (Cs : List (List SqPane)),
        (∀ γ ∈ Cs, (sqCycleBlack γ : Int) - (sqCycleWhite γ : Int) = 4 * sqCycleRot γ) →
        4 * (Cs.map sqCycleRot).sum =
          ((Cs.flatten.filter (fun p => sqIsBlack p.1)).length : Int) -
          ((Cs.flatten.filter (fun p => !sqIsBlack p.1)).length : Int) := by
      intro Cs
      induction Cs with
      | nil => intro _; simp
      | cons γ rest ih =>
        intro h
        have h1 := h γ List.mem_cons_self
        have h2 := ih (fun c hc => h c (List.mem_cons_of_mem γ hc))
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.filter_append, List.length_append]
        unfold sqCycleBlack sqCycleWhite at h1
        omega
    exact haux _ (fun γ hγ => (sq_cycle_winding_and_len P (hCs.all_cycles γ hγ)).1)
  -- Step 2: `flatten` has the exact same elements (and `Nodup`) as `P.bdryPanes`,
  -- so filtered lengths match `P.bdryPanes`.
  have hflat_nd : (FinPerm.cycleDecomp P.billiardPerm).flatten.Nodup := by
    have haux : ∀ (Cs : List (List SqPane)),
        (∀ c ∈ Cs, c.Nodup) →
        Cs.Pairwise (fun c₁ c₂ => ∀ x, x ∈ c₁ → x ∉ c₂) →
        Cs.flatten.Nodup := by
      intro Cs
      induction Cs with
      | nil => intro _ _; exact List.nodup_nil
      | cons c rest ih =>
        intro hnd hpw
        rw [List.pairwise_cons] at hpw
        simp only [List.flatten_cons]
        rw [List.nodup_append]
        refine ⟨hnd c List.mem_cons_self, ih (fun d hd => hnd d (List.mem_cons_of_mem c hd)) hpw.2, ?_⟩
        intro a ha b hb heq
        subst heq
        obtain ⟨d, hd, had⟩ := List.mem_flatten.mp hb
        exact hpw.1 d hd a ha had
    exact haux _ (fun c hc => (hCs.all_cycles c hc).nodup) hCs.pairwise_disjoint
  have hmem_flat : ∀ p, p ∈ (FinPerm.cycleDecomp P.billiardPerm).flatten ↔ p ∈ P.bdryPanes := by
    intro p
    rw [List.mem_flatten]
    exact (hCs.cover p).symm
  have hfilt_eq : ∀ (pred : SqPane → Bool),
      ((FinPerm.cycleDecomp P.billiardPerm).flatten.filter pred).length =
        (P.bdryPanes.filter pred).length := by
    intro pred
    have hle1 : ((FinPerm.cycleDecomp P.billiardPerm).flatten.filter pred).length ≤
        (P.bdryPanes.filter pred).length := by
      have hnd := hflat_nd.filter pred
      have hsub : ∀ x ∈ (FinPerm.cycleDecomp P.billiardPerm).flatten.filter pred,
          x ∈ P.bdryPanes.filter pred := by
        intro x hx
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨(hmem_flat x).mp h1, h2⟩
      exact length_le_of_inj_map _ _ hnd id hsub (fun _ _ _ _ h => h)
    have hle2 : (P.bdryPanes.filter pred).length ≤
        ((FinPerm.cycleDecomp P.billiardPerm).flatten.filter pred).length := by
      have hnd := P.bdryPanes_nodup.filter pred
      have hsub : ∀ x ∈ P.bdryPanes.filter pred,
          x ∈ (FinPerm.cycleDecomp P.billiardPerm).flatten.filter pred := by
        intro x hx
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨(hmem_flat x).mpr h1, h2⟩
      exact length_le_of_inj_map _ _ hnd id hsub (fun _ _ _ _ h => h)
    omega
  rw [hfilt_eq, hfilt_eq] at h4sum
  -- Step 3: `L_B - L_W = 4 * (A_B - A_W)` because every glued edge has 1 black and 1 white pane!
  have hLBW : ((P.bdryPanes.filter (fun p => sqIsBlack p.1)).length : Int) -
      ((P.bdryPanes.filter (fun p => !sqIsBlack p.1)).length : Int) =
      4 * ((P.blackArea : Int) - (P.whiteArea : Int)) := by
    -- Prove by induction on `P.glued`!
    have hind : ∀ (gl : List SqEdge) (hnd : gl.Nodup)
        (hval : ∀ e ∈ gl, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells),
        let Q : SqAssembly := ⟨P.cells, P.cells_nodup, gl, hnd, hval⟩
        ((Q.bdryPanes.filter (fun p => sqIsBlack p.1)).length : Int) -
        ((Q.bdryPanes.filter (fun p => !sqIsBlack p.1)).length : Int) =
        4 * ((P.blackArea : Int) - (P.whiteArea : Int)) := by
      intro gl
      induction gl with
      | nil =>
        intro hnd hval
        dsimp only
        -- When `gl = []`, `Q.bdryPanes = Q.allPanes`.
        have hbdry : (SqAssembly.mk P.cells P.cells_nodup [] hnd hval).bdryPanes =
            (SqAssembly.mk P.cells P.cells_nodup [] hnd hval).allPanes := by
          simp [SqAssembly.bdryPanes]
        rw [hbdry]
        unfold SqAssembly.allPanes SqAssembly.blackArea SqAssembly.whiteArea
        induction P.cells with
        | nil => simp
        | cons c rest ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append]
          cases hb : sqIsBlack c <;> simp [hb] <;> omega
      | cons e rest ih =>
        intro hnd hval
        obtain ⟨he, hrest_nd⟩ := List.nodup_cons.mp hnd
        have hrest_val : ∀ e' ∈ rest, e'.pane1.1 ∈ P.cells ∧ e'.pane2.1 ∈ P.cells :=
          fun e' he' => hval e' (List.mem_cons_of_mem e he')
        obtain ⟨h1, h2⟩ := hval e List.mem_cons_self
        let Q' : SqAssembly := ⟨P.cells, P.cells_nodup, rest, hrest_nd, hrest_val⟩
        let Q : SqAssembly := ⟨P.cells, P.cells_nodup, e :: rest, hnd, hval⟩
        have hih := ih hrest_nd hrest_val
        -- `Q.bdryPanes` removes `e.pane1` and `e.pane2` from `Q'.bdryPanes`, and one is black, one is white!
        have hb_opp : sqIsBlack e.pane2.1 = !sqIsBlack e.pane1.1 := by
          rw [← sqEdge_pane1_opp]; exact sqIsBlack_opp e.pane1
        have hp1_in : e.pane1 ∈ Q'.bdryPanes :=
          (Q'.mem_bdryPanes_iff _).mpr ⟨h1, by rw [sqPaneEdge_pane1]; exact he⟩
        have hp2_in : e.pane2 ∈ Q'.bdryPanes :=
          (Q'.mem_bdryPanes_iff _).mpr ⟨h2, by rw [sqPaneEdge_pane2]; exact he⟩
        have hp12_ne : e.pane1 ≠ e.pane2 := by
          rw [← sqEdge_pane1_opp]; exact (sqOppPane_ne e.pane1).symm
        have hdiff_filt : ∀ (pred : SqPane → Bool),
            (Q'.bdryPanes.filter pred).length =
            (Q.bdryPanes.filter pred).length +
            (if pred e.pane1 then 1 else 0) + (if pred e.pane2 then 1 else 0) := by
          intro pred
          -- Partition `Q'.bdryPanes.filter pred` by `p ∈ Q.bdryPanes` vs `p ∈ {e.pane1, e.pane2}`.
          have hmemQ : ∀ p, p ∈ Q.bdryPanes ↔ p ∈ Q'.bdryPanes ∧ p ≠ e.pane1 ∧ p ≠ e.pane2 := by
            intro p
            rw [Q.mem_bdryPanes_iff, Q'.mem_bdryPanes_iff]
            constructor
            · rintro ⟨hc, hngl⟩
              exact ⟨⟨hc, fun h => hngl (List.mem_cons_of_mem e h)⟩,
                fun h => hngl (by rw [h, sqPaneEdge_pane1]; exact List.mem_cons_self),
                fun h => hngl (by rw [h, sqPaneEdge_pane2]; exact List.mem_cons_self)⟩
            · rintro ⟨⟨hc, hngl⟩, hne1, hne2⟩
              refine ⟨hc, fun hmem => ?_⟩
              rcases List.mem_cons.mp hmem with hEq | hmem'
              · rcases (sqPaneEdge_eq_iff p e).mp hEq with h | h
                · exact hne1 h
                · exact hne2 h
              · exact hngl hmem'
          -- Build an explicit list `extra ++ Q.bdryPanes.filter pred` matching `Q'.bdryPanes.filter pred`
          let extra := ([e.pane1, e.pane2]).filter pred
          have hextra_len : extra.length =
              (if pred e.pane1 then 1 else 0) + (if pred e.pane2 then 1 else 0) := by
            unfold extra
            cases h1' : pred e.pane1 <;> cases h2' : pred e.pane2 <;> simp [h1', h2']
          have hnd_rhs : (extra ++ Q.bdryPanes.filter pred).Nodup := by
            rw [List.nodup_append]
            refine ⟨(by simp [hp12_ne] : ([e.pane1, e.pane2]).Nodup).filter pred,
              Q.bdryPanes_nodup.filter pred, ?_⟩
            intro a ha b hb heq
            subst heq
            have ha12 : a = e.pane1 ∨ a = e.pane2 := by
              have := (List.mem_filter.mp ha).1; simpa using this
            have hbQ := (hmemQ a).mp (List.mem_filter.mp hb).1
            rcases ha12 with rfl | rfl
            · exact hbQ.2.1 rfl
            · exact hbQ.2.2 rfl
          have hmem_iff : ∀ x, x ∈ Q'.bdryPanes.filter pred ↔ x ∈ extra ++ Q.bdryPanes.filter pred := by
            intro x
            rw [List.mem_filter, List.mem_append, List.mem_filter, List.mem_filter]
            constructor
            · rintro ⟨hxQ', hpx⟩
              by_cases hx1 : x = e.pane1
              · subst hx1; exact Or.inl ⟨by simp, hpx⟩
              · by_cases hx2 : x = e.pane2
                · subst hx2; exact Or.inl ⟨by simp, hpx⟩
                · exact Or.inr ⟨(hmemQ x).mpr ⟨hxQ', hx1, hx2⟩, hpx⟩
            · rintro (⟨hx12, hpx⟩ | ⟨hxQ, hpx⟩)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx12
                rcases hx12 with rfl | rfl
                · exact ⟨hp1_in, hpx⟩
                · exact ⟨hp2_in, hpx⟩
              · exact ⟨((hmemQ x).mp hxQ).1, hpx⟩
          have hle1 := length_le_of_inj_map _ _ (Q'.bdryPanes_nodup.filter pred) id
            (fun x hx => (hmem_iff x).mp hx) (fun _ _ _ _ h => h)
          have hle2 := length_le_of_inj_map _ _ hnd_rhs id
            (fun x hx => (hmem_iff x).mpr hx) (fun _ _ _ _ h => h)
          rw [List.length_append, hextra_len] at hle1 hle2
          omega
        have hB := hdiff_filt (fun p => sqIsBlack p.1)
        have hW := hdiff_filt (fun p => !sqIsBlack p.1)
        dsimp only [Q, Q'] at hB hW
        cases hb1 : sqIsBlack e.pane1.1 <;>
          simp only [hb1, hb_opp, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hB hW <;>
          omega
    exact hind P.glued P.glued_nodup P.glued_valid
  omega

/-- **Theorem 1 (Triangular-Grid Exact Parity Law):**
    For every finite triangular-grid assembly `P` (arbitrary holes `h ≥ 0`),
    `A ≡ L (mod 2)`, `c(P) ≡ A + I (mod 2)`, and `c(P) ≡ (A - L)/2 (mod 2)`. -/
theorem tri_parity_law (P : TriAssembly) :
    P.area % 2 = P.perim % 2 ∧
    P.cycleCount % 2 = (P.area + P.internal) % 2 ∧
    (P.cycleCount : Int) % 2 = (((P.area : Int) - (P.perim : Int)) / 2) % 2 := by
  have hmain : ∀ (gl : List TriEdge) (hnd : gl.Nodup)
      (hval : ∀ e ∈ gl, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells),
      (TriAssembly.mk P.cells P.cells_nodup gl hnd hval).cycleCount % 2 =
        (P.cells.length + gl.length) % 2 := by
    intro gl
    induction gl with
    | nil =>
      intro hnd hval
      rw [TriAssembly.cycleCount_unglued _ rfl]
      simp [TriAssembly.area]
    | cons e rest ih =>
      intro hnd hval
      obtain ⟨he, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hrest_val : ∀ e' ∈ rest, e'.pane1.1 ∈ P.cells ∧ e'.pane2.1 ∈ P.cells :=
        fun e' he' => hval e' (List.mem_cons_of_mem e he')
      obtain ⟨h1, h2⟩ := hval e List.mem_cons_self
      let P' : TriAssembly := ⟨P.cells, P.cells_nodup, rest, hrest_nd, hrest_val⟩
      have hpm := P'.cycleCount_glueEdge_pm_one e he h1 h2
      have hih := ih hrest_nd hrest_val
      have hsame : (TriAssembly.mk P.cells P.cells_nodup (e :: rest) hnd hval).cycleCount =
          (P'.glueEdge e he h1 h2).cycleCount := rfl
      rw [hsame]
      simp only [List.length_cons]
      dsimp only [P'] at hpm ⊢
      rcases hpm with h | h <;> omega
  have h1 : P.cycleCount % 2 = (P.area + P.internal) % 2 := hmain P.glued P.glued_nodup P.glued_valid
  have hperim := P.three_area_eq_two_internal_add_perim
  refine ⟨by omega, h1, by omega⟩

/-- **Corollary 1.1 ($\mathcal{G}_3$ Parity Obstruction to Ergodicity):**
    A triangular-grid assembly can be ergodic (`c(P) = 1`) only if `A - L ≡ 2 (mod 4)`. -/
theorem tri_ergodic_parity_obstruction (P : TriAssembly) (herg : P.cycleCount = 1) :
    ((P.area : Int) - (P.perim : Int)) % 4 = 2 := by
  have h1 := (tri_parity_law P).1
  have h3 := (tri_parity_law P).2.2
  rw [herg] at h3
  omega

/-- **Theorem 1 ($\mathcal{G}_3$ Minimum Cycle Length):**
    Every billiard cycle `γ` of `P : TriAssembly` has length `≥ 3`. -/
theorem tri_cycle_min_len (P : TriAssembly) {γ : List TriPane}
    (hγ : FinPerm.IsCycle P.billiardPerm γ) :
    3 ≤ γ.length := by
  have hne0 : γ.length ≠ 0 := fun h => hγ.ne_nil (List.eq_nil_of_length_eq_zero h)
  have hne1 : γ.length ≠ 1 := by
    intro hlen1
    rcases γ with _ | ⟨p₀, _ | _⟩ <;> try (simp at hlen1)
    have hloop := (P.tri_no_interior_loop (hγ.subset p₀ (by simp))).1
    exact hloop (hγ.wrap (by simp))
  have hne2 : γ.length ≠ 2 := by
    intro hlen2
    rcases γ with _ | ⟨p₀, _ | ⟨p₁, _ | _⟩⟩ <;> try (simp at hlen2)
    have h01 : P.triRay p₀ = p₁ := hγ.chain.1
    have h10 : P.triRay p₁ = p₀ := hγ.wrap (by simp)
    have hk₀ := (P.triRay_steps_le (hγ.subset p₀ (by simp))).1
    have hk₁ := (P.triRay_steps_le (hγ.subset p₁ (by simp))).1
    obtain ⟨hx₀, hy₀⟩ := P.triRay_mid2 p₀
    obtain ⟨hx₁, hy₁⟩ := P.triRay_mid2 p₁
    rw [h01] at hx₀ hy₀; rw [h10] at hx₁ hy₁
    have hsumx : (P.triRaySteps p₀ : Int) * (triDirVec (triEnterDir p₀)).1 +
                 (P.triRaySteps p₁ : Int) * (triDirVec (triEnterDir p₁)).1 = 0 := by omega
    have hsumy : (P.triRaySteps p₀ : Int) * (triDirVec (triEnterDir p₀)).2 +
                 (P.triRaySteps p₁ : Int) * (triDirVec (triEnterDir p₁)).2 = 0 := by omega
    cases hd0 : triEnterDir p₀ with
    | mk d0 hlt0 =>
      cases hd1 : triEnterDir p₁ with
      | mk d1 hlt1 =>
        rw [hd0, hd1] at hsumx hsumy
        match d0, hlt0, d1, hlt1 with
        | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _
        | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _
        | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ =>
          simp [triDirVec] at hsumx hsumy; omega
  omega

/-! ## Section 3: Theorem 2 — Sharp Dual-Betti Topological Upper Bound (Both Grids, Arbitrary $h \ge 0$) -/

section GraphSpanningTree

/-- Undirected reachability in a finite graph with edge list `es : List E` and endpoint maps `u, v : E → V`. -/
inductive Reach {V E : Type} (u v : E → V) (es : List E) : V → V → Prop where
  | refl (x : V) : Reach u v es x x
  | step {x y z : V} {e : E} (he : e ∈ es) (hxy : (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x))
      (hyz : Reach u v es y z) : Reach u v es x z

theorem reach_trans {V E : Type} {u v : E → V} {es : List E} {x y z : V}
    (h1 : Reach u v es x y) (h2 : Reach u v es y z) : Reach u v es x z := by
  induction h1 with
  | refl _ => exact h2
  | step he hxy _ ih => exact Reach.step he hxy (ih h2)

theorem reach_symm {V E : Type} {u v : E → V} {es : List E} {x y : V}
    (h : Reach u v es x y) : Reach u v es y x := by
  induction h with
  | refl _ => exact Reach.refl _
  | step he hxy _ ih =>
    exact reach_trans ih (Reach.step he (Or.symm hxy) (Reach.refl _))

theorem reach_mono {V E : Type} {u v : E → V} {es₁ es₂ : List E}
    (hsub : ∀ e ∈ es₁, e ∈ es₂) {x y : V} (h : Reach u v es₁ x y) :
    Reach u v es₂ x y := by
  induction h with
  | refl _ => exact Reach.refl _
  | step he hxy _ ih => exact Reach.step (hsub _ he) hxy ih

/-- A finite graph `(V, es)` is connected iff `V ≠ []` and every pair of vertices is reachable. -/
def GraphConnected {V E : Type} (u v : E → V) (vs : List V) (es : List E) : Prop :=
  vs ≠ [] ∧ ∀ x ∈ vs, ∀ y ∈ vs, Reach u v es x y

/-- A list of edges `tree` is a spanning tree sequence built in order:
    each edge `e` joins two endpoints that were NOT yet reachable in the earlier edges. -/
def IsForestSeq {V E : Type} (u v : E → V) : List E → Prop
  | [] => True
  | e :: rest => ¬ Reach u v rest (u e) (v e) ∧ IsForestSeq u v rest

/-- Every connected finite graph on `n ≥ 1` vertices contains an acyclic spanning-tree
    edge sequence `T ⊆ es` of length `n - 1` (with `T.Nodup`). -/
theorem exists_spanning_forest {V E : Type} [DecidableEq V] [DecidableEq E]
    (u v : E → V) (vs : List V) (hvs_nd : vs.Nodup)
    (es : List E) (hvalid : ∀ e ∈ es, u e ∈ vs ∧ v e ∈ vs)
    (hconn : GraphConnected u v vs es) :
    ∃ T : List E, T.Nodup ∧ (∀ e ∈ T, e ∈ es) ∧ IsForestSeq u v T ∧ T.length + 1 = vs.length := by
  -- Grow a tree `T` starting from a single root vertex `r ∈ vs` (`reached = [r]`, `T = []`).
  -- At each step, if `reached.length < vs.length`, connectivity gives an edge in `es`
  -- crossing from `reached` to `vs \ reached`, which cannot connect two vertices already reachable in `T`!
  obtain ⟨hne, hall⟩ := hconn
  cases hvsEq : vs with
  | nil => exact absurd hvsEq hne
  | cons r vs_tail =>
    have hr_in : r ∈ vs := by rw [hvsEq]; simp
    have hgrow : ∀ (k : Nat) (T : List E) (reached : List V),
        T.Nodup →
        (∀ e ∈ T, e ∈ es) →
        IsForestSeq u v T →
        reached.Nodup →
        (∀ x ∈ reached, x ∈ vs) →
        r ∈ reached →
        (∀ x ∈ reached, Reach u v T r x) →
        (∀ e ∈ T, u e ∈ reached ∧ v e ∈ reached) →
        reached.length = T.length + 1 →
        vs.length - reached.length = k →
        ∃ T' : List E, T'.Nodup ∧ (∀ e ∈ T', e ∈ es) ∧ IsForestSeq u v T' ∧ T'.length + 1 = vs.length := by
      intro k
      induction k with
      | zero =>
        intro T reached hTnd hTsub hTfor hRnd hRsub _ _ _ hRlen hdiff
        have hle := length_le_of_inj_map reached vs hRnd id hRsub (fun _ _ _ _ h => h)
        exact ⟨T, hTnd, hTsub, hTfor, by omega⟩
      | succ k ih =>
        intro T reached hTnd hTsub hTfor hRnd hRsub hrR hReach hTend hRlen hdiff
        -- There exists `w ∈ vs` with `w ∉ reached`.
        have hex_out : ∃ w ∈ vs, w ∉ reached := by
          have hall_in : ¬ (∀ w ∈ vs, w ∈ reached) := by
            intro h
            have hle := length_le_of_inj_map vs reached hvs_nd id h (fun _ _ _ _ h' => h')
            omega
          -- Find such `w` by induction on `vs` (constructive without Choice!).
          have hfind : ∀ l : List V, (¬ ∀ w ∈ l, w ∈ reached) → ∃ w ∈ l, w ∉ reached := by
            intro l
            induction l with
            | nil => intro h; exfalso; exact h (fun _ hx => by simp at hx)
            | cons a t ihl =>
              intro h
              by_cases ha : a ∈ reached
              · have ht : ¬ ∀ w ∈ t, w ∈ reached := fun h' => h fun w hw => by
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact ha
                  · exact h' w hw'
                obtain ⟨w, hw, hwn⟩ := ihl ht
                exact ⟨w, List.mem_cons_of_mem a hw, hwn⟩
              · exact ⟨a, List.mem_cons_self, ha⟩
          exact hfind vs hall_in
        obtain ⟨w, hw_vs, hw_notR⟩ := hex_out
        -- Walk along a path in `es` from `r ∈ reached` to `w ∉ reached` to find a crossing edge `e ∈ es`!
        have hcross : ∀ {x y : V}, Reach u v es x y → x ∈ reached → y ∉ reached →
            ∃ e ∈ es, (u e ∈ reached ∧ v e ∉ reached) ∨ (v e ∈ reached ∧ u e ∉ reached) := by
          intro x y hpath
          induction hpath with
          | refl _ => intro hx hnx; exact absurd hx hnx
          | @step a b c e he hab hbc ihp =>
            intro haR hncR
            by_cases hbR : b ∈ reached
            · exact ihp hbR hncR
            · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨e, he, Or.inl ⟨haR, hbR⟩⟩
              · exact ⟨e, he, Or.inr ⟨haR, hbR⟩⟩
        obtain ⟨e, he_es, hcr⟩ := hcross (hall r hr_in w hw_vs) hrR hw_notR
        -- `e ∉ T` because all edges in `T` have both endpoints in `reached`!
        have he_notT : e ∉ T := fun heT => by
          obtain ⟨huR, hvR⟩ := hTend e heT
          rcases hcr with ⟨_, hnv⟩ | ⟨_, hnu⟩
          · exact hnv hvR
          · exact hnu huR
        -- Neither endpoint can reach the other in `T` because `reached` is closed under `T`!
        have hT_closed : ∀ {x y : V}, Reach u v T x y → x ∈ reached → y ∈ reached := by
          intro x y hp
          induction hp with
          | refl _ => intro hx; exact hx
          | @step a b c e' he' hab _ ihp =>
            intro _
            obtain ⟨huR, hvR⟩ := hTend e' he'
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ihp hvR
            · exact ihp huR
        have hno_reach : ¬ Reach u v T (u e) (v e) := fun hr' => by
          rcases hcr with ⟨huR, hnvR⟩ | ⟨hvR, hnuR⟩
          · exact hnvR (hT_closed hr' huR)
          · exact hnuR (hT_closed (reach_symm hr') hvR)
        -- Pick the new vertex `z` outside `reached`.
        rcases hcr with ⟨huR, hnvR⟩ | ⟨hvR, hnuR⟩
        · apply ih (e :: T) (v e :: reached)
            (List.nodup_cons.mpr ⟨he_notT, hTnd⟩)
            (fun e' he' => by rcases List.mem_cons.mp he' with rfl | h'; exact he_es; exact hTsub e' h')
            ⟨hno_reach, hTfor⟩
            (List.nodup_cons.mpr ⟨hnvR, hRnd⟩)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h'
              · exact (hvalid e he_es).2
              · exact hRsub x h')
            (List.mem_cons_of_mem _ hrR)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h'
              · exact reach_trans (reach_mono (fun _ h => List.mem_cons_of_mem e h) (hReach (u e) huR))
                  (Reach.step List.mem_cons_self (Or.inl ⟨rfl, rfl⟩) (Reach.refl _))
              · exact reach_mono (fun _ h => List.mem_cons_of_mem e h) (hReach x h'))
            (fun e' he' => by
              rcases List.mem_cons.mp he' with rfl | h'
              · exact ⟨List.mem_cons_of_mem _ huR, List.mem_cons_self⟩
              · exact ⟨List.mem_cons_of_mem _ (hTend e' h').1, List.mem_cons_of_mem _ (hTend e' h').2⟩)
            (by simp [hRlen])
            (by simp; omega)
        · apply ih (e :: T) (u e :: reached)
            (List.nodup_cons.mpr ⟨he_notT, hTnd⟩)
            (fun e' he' => by rcases List.mem_cons.mp he' with rfl | h'; exact he_es; exact hTsub e' h')
            ⟨hno_reach, hTfor⟩
            (List.nodup_cons.mpr ⟨hnuR, hRnd⟩)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h'
              · exact (hvalid e he_es).1
              · exact hRsub x h')
            (List.mem_cons_of_mem _ hrR)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h'
              · exact reach_trans (reach_mono (fun _ h => List.mem_cons_of_mem e h) (hReach (v e) hvR))
                  (Reach.step List.mem_cons_self (Or.inr ⟨rfl, rfl⟩) (Reach.refl _))
              · exact reach_mono (fun _ h => List.mem_cons_of_mem e h) (hReach x h'))
            (fun e' he' => by
              rcases List.mem_cons.mp he' with rfl | h'
              · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hvR⟩
              · exact ⟨List.mem_cons_of_mem _ (hTend e' h').1, List.mem_cons_of_mem _ (hTend e' h').2⟩)
            (by simp [hRlen])
            (by simp; omega)
    have hres := hgrow (vs.length - 1) [] [r] List.nodup_nil (fun _ h => by simp at h) trivial
      (by simp) (fun x hx => by simp at hx; exact hx ▸ hr_in) (by simp)
      (fun x hx => by simp at hx; rw [hx]; exact Reach.refl r)
      (fun _ h => by simp at h) rfl rfl
    simpa [← hvsEq] using hres

end GraphSpanningTree

/-- Dual-graph connectivity of a square-grid assembly `P`. -/
def SqAssembly.IsConnected (P : SqAssembly) : Prop :=
  GraphConnected (fun e : SqEdge => e.pane1.1) (fun e : SqEdge => e.pane2.1) P.cells P.glued

/-- Dual-graph connectivity of a triangular-grid assembly `P`. -/
def TriAssembly.IsConnected (P : TriAssembly) : Prop :=
  GraphConnected (fun e : TriEdge => e.pane1.1) (fun e : TriEdge => e.pane2.1) P.cells P.glued

/-- A ray step in `SqAssembly` stays within the same dual-graph connected component! -/
private theorem sqRay_same_component (P : SqAssembly) (p : SqPane) :
    Reach (fun e : SqEdge => e.pane1.1) (fun e : SqEdge => e.pane2.1) P.glued p.1 (P.sqRay p).1 := by
  have haux : ∀ (fuel : Nat) (q : SqPane) (k : Nat),
      Reach (fun e : SqEdge => e.pane1.1) (fun e : SqEdge => e.pane2.1) P.glued
        q.1 (P.sqRayTraceAux fuel q k).1.1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro q k
      simp only [SqAssembly.sqRayTraceAux]
      have hc : (sqCellExit q).1 = q.1 := by unfold sqCellExit; cases sqIsBlack q.1 <;> rfl
      rw [hc]; exact Reach.refl _
    | succ fuel ih =>
      intro q k
      simp only [SqAssembly.sqRayTraceAux]
      split
      · rename_i hgl
        let e := sqPaneEdge (sqCellExit q)
        have hstep : Reach (fun e : SqEdge => e.pane1.1) (fun e : SqEdge => e.pane2.1) P.glued
            q.1 (sqOppPane (sqCellExit q)).1 := by
          have hc : (sqCellExit q).1 = q.1 := by unfold sqCellExit; cases sqIsBlack q.1 <;> rfl
          rcases (sqPaneEdge_eq_iff (sqCellExit q) e).mp rfl with h1 | h2
          · have hopp : sqOppPane (sqCellExit q) = e.pane2 := by rw [h1, sqEdge_pane1_opp]
            rw [hopp]
            exact Reach.step hgl (Or.inl ⟨by rw [← h1, hc], rfl⟩) (Reach.refl _)
          · have hopp : sqOppPane (sqCellExit q) = e.pane1 := by rw [h2, sqEdge_pane2_opp]
            rw [hopp]
            exact Reach.step hgl (Or.inr ⟨rfl, by rw [← h2, hc]⟩) (Reach.refl _)
        exact reach_trans hstep (ih (sqOppPane (sqCellExit q)) (k + 1))
      · have hc : (sqCellExit q).1 = q.1 := by unfold sqCellExit; cases sqIsBlack q.1 <;> rfl
        rw [hc]; exact Reach.refl _
  exact haux P.cells.length p 0

/-- Same-cycle panes in `SqAssembly` must lie in the same dual-graph connected component! -/
private theorem sq_sameCycle_implies_reach (P : SqAssembly) {p₁ p₂ : SqPane}
    (h : FinPerm.SameCycle P.billiardPerm p₁ p₂) :
    Reach (fun e : SqEdge => e.pane1.1) (fun e : SqEdge => e.pane2.1) P.glued p₁.1 p₂.1 := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing p₁ with
  | zero => exact Reach.refl _
  | succ n ih =>
    exact reach_trans (sqRay_same_component P p₁) (ih (p₁ := P.sqRay p₁))

/-- A ray step in `TriAssembly` stays within the same dual-graph connected component! -/
private theorem triRay_same_component (P : TriAssembly) (p : TriPane) :
    Reach (fun e : TriEdge => e.pane1.1) (fun e : TriEdge => e.pane2.1) P.glued p.1 (P.triRay p).1 := by
  have haux : ∀ (fuel : Nat) (q : TriPane) (k : Nat),
      Reach (fun e : TriEdge => e.pane1.1) (fun e : TriEdge => e.pane2.1) P.glued
        q.1 (P.triRayTraceAux fuel q k).1.1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro q k
      simp only [TriAssembly.triRayTraceAux]
      have hc : (triCellExit q).1 = q.1 := by unfold triCellExit; cases q.1.2.2 <;> rfl
      rw [hc]; exact Reach.refl _
    | succ fuel ih =>
      intro q k
      simp only [TriAssembly.triRayTraceAux]
      split
      · rename_i hgl
        let e := triPaneEdge (triCellExit q)
        have hstep : Reach (fun e : TriEdge => e.pane1.1) (fun e : TriEdge => e.pane2.1) P.glued
            q.1 (triOppPane (triCellExit q)).1 := by
          have hc : (triCellExit q).1 = q.1 := by unfold triCellExit; cases q.1.2.2 <;> rfl
          rcases (triPaneEdge_eq_iff (triCellExit q) e).mp rfl with h1 | h2
          · have hopp : triOppPane (triCellExit q) = e.pane2 := by rw [h1, triEdge_pane1_opp]
            rw [hopp]
            exact Reach.step hgl (Or.inl ⟨by rw [← h1, hc], rfl⟩) (Reach.refl _)
          · have hopp : triOppPane (triCellExit q) = e.pane1 := by rw [h2, triEdge_pane2_opp]
            rw [hopp]
            exact Reach.step hgl (Or.inr ⟨rfl, by rw [← h2, hc]⟩) (Reach.refl _)
        exact reach_trans hstep (ih (triOppPane (triCellExit q)) (k + 1))
      · have hc : (triCellExit q).1 = q.1 := by unfold triCellExit; cases q.1.2.2 <;> rfl
        rw [hc]; exact Reach.refl _
  exact haux P.cells.length p 0

private theorem tri_sameCycle_implies_reach (P : TriAssembly) {p₁ p₂ : TriPane}
    (h : FinPerm.SameCycle P.billiardPerm p₁ p₂) :
    Reach (fun e : TriEdge => e.pane1.1) (fun e : TriEdge => e.pane2.1) P.glued p₁.1 p₂.1 := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing p₁ with
  | zero => exact Reach.refl _
  | succ n ih =>
    exact reach_trans (triRay_same_component P p₁) (ih (p₁ := P.triRay p₁))

/-- Order-invariance of `SqAssembly.cycleCount` with respect to `glued` edge set! -/
theorem SqAssembly.cycleCount_eq_of_glued_iff (P Q : SqAssembly)
    (hcells : P.cells = Q.cells) (hgl : ∀ e, e ∈ P.glued ↔ e ∈ Q.glued) :
    P.cycleCount = Q.cycleCount := by
  have hray_aux : ∀ (f : Nat) (p : SqPane) (k : Nat),
      P.sqRayTraceAux f p k = Q.sqRayTraceAux f p k := by
    intro f
    induction f with
    | zero => intro _ _; rfl
    | succ f ih =>
      intro p k; simp only [SqAssembly.sqRayTraceAux, hgl]
      split
      · exact ih _ _
      · rfl
  apply FinPerm.cycleCount_eq_of_ext
  · intro x
    simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hcells, hgl]
  · intro x _
    simp only [billiardPerm, FinPerm.ofLeftInv, sqRay, hcells]
    exact congrArg Prod.fst (hray_aux Q.cells.length x 0)

/-- Order-invariance of `TriAssembly.cycleCount` with respect to `glued` edge set! -/
theorem TriAssembly.cycleCount_eq_of_glued_iff (P Q : TriAssembly)
    (hcells : P.cells = Q.cells) (hgl : ∀ e, e ∈ P.glued ↔ e ∈ Q.glued) :
    P.cycleCount = Q.cycleCount := by
  have hray_aux : ∀ (f : Nat) (p : TriPane) (k : Nat),
      P.triRayTraceAux f p k = Q.triRayTraceAux f p k := by
    intro f
    induction f with
    | zero => intro _ _; rfl
    | succ f ih =>
      intro p k; simp only [TriAssembly.triRayTraceAux, hgl]
      split
      · exact ih _ _
      · rfl
  apply FinPerm.cycleCount_eq_of_ext
  · intro x
    simp only [billiardPerm, FinPerm.ofLeftInv, mem_bdryPanes_iff, hcells, hgl]
  · intro x _
    simp only [billiardPerm, FinPerm.ofLeftInv, triRay, hcells]
    exact congrArg Prod.fst (hray_aux Q.cells.length x 0)

/-- **Theorem 2 (Sharp Dual-Betti Topological Upper Bound — Square Grid $\mathcal{G}_4$):**
    For every connected square-grid assembly `P` (arbitrary holes `h ≥ 0`),
    `c(P) ≤ I - A + 2`, equivalently `2 * c(P) + L ≤ 2 * A + 4` (`c ≤ A - L/2 + 2`). -/
theorem sq_dual_betti_bound (P : SqAssembly) (hconn : P.IsConnected) :
    P.cycleCount + P.area ≤ P.internal + 2 ∧
    2 * P.cycleCount + P.perim ≤ 2 * P.area + 4 := by
  obtain ⟨T, hTnd, hTsub, hTfor, hTlen⟩ :=
    exists_spanning_forest (fun e : SqEdge => e.pane1.1) (fun e : SqEdge => e.pane2.1)
      P.cells P.cells_nodup P.glued P.glued_valid hconn
  -- Step 1: Gluing the spanning tree `T` reduces `cycleCount` from `A` to `A - |T| = 1`.
  have htree_cyc : ∀ (F : List SqEdge) (hnd : F.Nodup)
      (hval : ∀ e ∈ F, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells),
      IsForestSeq (fun e : SqEdge => e.pane1.1) (fun e : SqEdge => e.pane2.1) F →
      (SqAssembly.mk P.cells P.cells_nodup F hnd hval).cycleCount + F.length = P.cells.length := by
    intro F
    induction F with
    | nil =>
      intro hnd hval _
      rw [SqAssembly.cycleCount_unglued _ rfl]
      simp [SqAssembly.area]
    | cons e rest ih =>
      intro hnd hval hfor
      obtain ⟨he, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hrest_val : ∀ e' ∈ rest, e'.pane1.1 ∈ P.cells ∧ e'.pane2.1 ∈ P.cells :=
        fun e' he' => hval e' (List.mem_cons_of_mem e he')
      obtain ⟨h1, h2⟩ := hval e List.mem_cons_self
      let P' : SqAssembly := ⟨P.cells, P.cells_nodup, rest, hrest_nd, hrest_val⟩
      have hdiff : ¬ FinPerm.SameCycle P'.billiardPerm e.pane1 e.pane2 :=
        fun hsame => hfor.1 (sq_sameCycle_implies_reach P' hsame)
      have hdec := P'.cycleCount_glueEdge_diff e he h1 h2 hdiff
      have hih := ih hrest_nd hrest_val hfor.2
      have hsame : (SqAssembly.mk P.cells P.cells_nodup (e :: rest) hnd hval).cycleCount =
          (P'.glueEdge e he h1 h2).cycleCount := rfl
      rw [hsame]; simp only [List.length_cons]
      dsimp only [P'] at hdec ⊢
      omega
  -- Step 2: Gluing the remaining `R = P.glued.filter (· ∉ T)` edges increases `cycleCount` by at most `|R|`.
  let R := P.glued.filter (fun e => decide (e ∉ T))
  have hR_add : ∀ (extra : List SqEdge) (hnd : (extra ++ T).Nodup)
      (hval : ∀ e ∈ extra ++ T, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells),
      (SqAssembly.mk P.cells P.cells_nodup (extra ++ T) hnd hval).cycleCount ≤
        (SqAssembly.mk P.cells P.cells_nodup T (List.nodup_append.mp hnd).2.1
          (fun e he => hval e (List.mem_append_right _ he))).cycleCount + extra.length := by
    intro extra
    induction extra with
    | nil => intro _ _; simp
    | cons e rest ih =>
      intro hnd hval
      obtain ⟨he, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hrest_val : ∀ e' ∈ rest ++ T, e'.pane1.1 ∈ P.cells ∧ e'.pane2.1 ∈ P.cells :=
        fun e' he' => hval e' (List.mem_cons_of_mem e he')
      obtain ⟨h1, h2⟩ := hval e List.mem_cons_self
      let P' : SqAssembly := ⟨P.cells, P.cells_nodup, rest ++ T, hrest_nd, hrest_val⟩
      have hpm := P'.cycleCount_glueEdge_pm_one e he h1 h2
      have hih := ih hrest_nd hrest_val
      have hsame : (SqAssembly.mk P.cells P.cells_nodup ((e :: rest) ++ T) hnd hval).cycleCount =
          (P'.glueEdge e he h1 h2).cycleCount := rfl
      rw [hsame]; simp only [List.length_cons]
      dsimp only [P'] at hpm ⊢
      rcases hpm with h | h <;> omega
  have hRT_nd : (R ++ T).Nodup := by
    rw [List.nodup_append]
    refine ⟨P.glued_nodup.filter _, hTnd, ?_⟩
    intro a ha b hb heq; subst heq
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) hb
  have hRT_iff : ∀ e, e ∈ P.glued ↔ e ∈ R ++ T := by
    intro e
    rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
    constructor
    · intro he
      by_cases hT : e ∈ T
      · exact Or.inr hT
      · exact Or.inl ⟨he, hT⟩
    · rintro (⟨he, _⟩ | hT)
      · exact he
      · exact hTsub e hT
  have hRT_val : ∀ e ∈ R ++ T, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells :=
    fun e he => P.glued_valid e ((hRT_iff e).mpr he)
  let Q : SqAssembly := ⟨P.cells, P.cells_nodup, R ++ T, hRT_nd, hRT_val⟩
  have hPQ : P.cycleCount = Q.cycleCount := SqAssembly.cycleCount_eq_of_glued_iff P Q rfl hRT_iff
  have hRT_len : R.length + T.length = P.glued.length := by
    have hle1 := length_le_of_inj_map (R ++ T) P.glued hRT_nd id
      (fun e he => (hRT_iff e).mpr he) (fun _ _ _ _ h => h)
    have hle2 := length_le_of_inj_map P.glued (R ++ T) P.glued_nodup id
      (fun e he => (hRT_iff e).mp he) (fun _ _ _ _ h => h)
    rw [List.length_append] at hle1 hle2; omega
  have hT_c := htree_cyc T hTnd (fun e he => P.glued_valid e (hTsub e he)) hTfor
  have hQ_le := hR_add R hRT_nd hRT_val
  dsimp only [Q] at hPQ
  have hperim := P.four_area_eq_two_internal_add_perim
  unfold SqAssembly.area SqAssembly.internal at hperim ⊢
  refine ⟨by omega, by omega⟩

/-- **Theorem 2 (Sharp Dual-Betti Topological Upper Bound — Triangular Grid $\mathcal{G}_3$):**
    For every connected triangular-grid assembly `P` (arbitrary holes `h ≥ 0`),
    `c(P) ≤ I - A + 2`, equivalently `2 * c(P) + L ≤ A + 4` (`c ≤ (A - L)/2 + 2`). -/
theorem tri_dual_betti_bound (P : TriAssembly) (hconn : P.IsConnected) :
    P.cycleCount + P.area ≤ P.internal + 2 ∧
    2 * P.cycleCount + P.perim ≤ P.area + 4 := by
  obtain ⟨T, hTnd, hTsub, hTfor, hTlen⟩ :=
    exists_spanning_forest (fun e : TriEdge => e.pane1.1) (fun e : TriEdge => e.pane2.1)
      P.cells P.cells_nodup P.glued P.glued_valid hconn
  have htree_cyc : ∀ (F : List TriEdge) (hnd : F.Nodup)
      (hval : ∀ e ∈ F, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells),
      IsForestSeq (fun e : TriEdge => e.pane1.1) (fun e : TriEdge => e.pane2.1) F →
      (TriAssembly.mk P.cells P.cells_nodup F hnd hval).cycleCount + F.length = P.cells.length := by
    intro F
    induction F with
    | nil =>
      intro hnd hval _
      rw [TriAssembly.cycleCount_unglued _ rfl]
      simp [TriAssembly.area]
    | cons e rest ih =>
      intro hnd hval hfor
      obtain ⟨he, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hrest_val : ∀ e' ∈ rest, e'.pane1.1 ∈ P.cells ∧ e'.pane2.1 ∈ P.cells :=
        fun e' he' => hval e' (List.mem_cons_of_mem e he')
      obtain ⟨h1, h2⟩ := hval e List.mem_cons_self
      let P' : TriAssembly := ⟨P.cells, P.cells_nodup, rest, hrest_nd, hrest_val⟩
      have hdiff : ¬ FinPerm.SameCycle P'.billiardPerm e.pane1 e.pane2 :=
        fun hsame => hfor.1 (tri_sameCycle_implies_reach P' hsame)
      have hdec := P'.cycleCount_glueEdge_diff e he h1 h2 hdiff
      have hih := ih hrest_nd hrest_val hfor.2
      have hsame : (TriAssembly.mk P.cells P.cells_nodup (e :: rest) hnd hval).cycleCount =
          (P'.glueEdge e he h1 h2).cycleCount := rfl
      rw [hsame]; simp only [List.length_cons]
      dsimp only [P'] at hdec ⊢
      omega
  let R := P.glued.filter (fun e => decide (e ∉ T))
  have hR_add : ∀ (extra : List TriEdge) (hnd : (extra ++ T).Nodup)
      (hval : ∀ e ∈ extra ++ T, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells),
      (TriAssembly.mk P.cells P.cells_nodup (extra ++ T) hnd hval).cycleCount ≤
        (TriAssembly.mk P.cells P.cells_nodup T (List.nodup_append.mp hnd).2.1
          (fun e he => hval e (List.mem_append_right _ he))).cycleCount + extra.length := by
    intro extra
    induction extra with
    | nil => intro _ _; simp
    | cons e rest ih =>
      intro hnd hval
      obtain ⟨he, hrest_nd⟩ := List.nodup_cons.mp hnd
      have hrest_val : ∀ e' ∈ rest ++ T, e'.pane1.1 ∈ P.cells ∧ e'.pane2.1 ∈ P.cells :=
        fun e' he' => hval e' (List.mem_cons_of_mem e he')
      obtain ⟨h1, h2⟩ := hval e List.mem_cons_self
      let P' : TriAssembly := ⟨P.cells, P.cells_nodup, rest ++ T, hrest_nd, hrest_val⟩
      have hpm := P'.cycleCount_glueEdge_pm_one e he h1 h2
      have hih := ih hrest_nd hrest_val
      have hsame : (TriAssembly.mk P.cells P.cells_nodup ((e :: rest) ++ T) hnd hval).cycleCount =
          (P'.glueEdge e he h1 h2).cycleCount := rfl
      rw [hsame]; simp only [List.length_cons]
      dsimp only [P'] at hpm ⊢
      rcases hpm with h | h <;> omega
  have hRT_nd : (R ++ T).Nodup := by
    rw [List.nodup_append]
    refine ⟨P.glued_nodup.filter _, hTnd, ?_⟩
    intro a ha b hb heq; subst heq
    exact (of_decide_eq_true (List.mem_filter.mp ha).2) hb
  have hRT_iff : ∀ e, e ∈ P.glued ↔ e ∈ R ++ T := by
    intro e
    rw [List.mem_append, List.mem_filter, decide_eq_true_iff]
    constructor
    · intro he
      by_cases hT : e ∈ T
      · exact Or.inr hT
      · exact Or.inl ⟨he, hT⟩
    · rintro (⟨he, _⟩ | hT)
      · exact he
      · exact hTsub e hT
  have hRT_val : ∀ e ∈ R ++ T, e.pane1.1 ∈ P.cells ∧ e.pane2.1 ∈ P.cells :=
    fun e he => P.glued_valid e ((hRT_iff e).mpr he)
  let Q : TriAssembly := ⟨P.cells, P.cells_nodup, R ++ T, hRT_nd, hRT_val⟩
  have hPQ : P.cycleCount = Q.cycleCount := TriAssembly.cycleCount_eq_of_glued_iff P Q rfl hRT_iff
  have hRT_len : R.length + T.length = P.glued.length := by
    have hle1 := length_le_of_inj_map (R ++ T) P.glued hRT_nd id
      (fun e he => (hRT_iff e).mpr he) (fun _ _ _ _ h => h)
    have hle2 := length_le_of_inj_map P.glued (R ++ T) P.glued_nodup id
      (fun e he => (hRT_iff e).mp he) (fun _ _ _ _ h => h)
    rw [List.length_append] at hle1 hle2; omega
  have hT_c := htree_cyc T hTnd (fun e he => P.glued_valid e (hTsub e he)) hTfor
  have hQ_le := hR_add R hRT_nd hRT_val
  dsimp only [Q] at hPQ
  have hperim := P.three_area_eq_two_internal_add_perim
  unfold TriAssembly.area TriAssembly.internal at hperim ⊢
  refine ⟨by omega, by omega⟩

/-- **Theorem 2 (Dual-Graph Euler Identity & Topological Formulation):**
    Given Euler's planar formula `A - I + (1 + V_int + h - p) = 2` for the embedded dual
    graph `G*(P)` (with `V_int` interior grid vertices, `h` holes, and pinch multiplicity `p`),
    the dual Betti number satisfies `I - A + 1 = V_int + h - p`, and therefore
    `c(P) ≤ 1 + V_int + h - p`. -/
theorem dual_betti_euler_bound (A I c V_int h p : Int)
    (heuler : A - I + (1 + V_int + h - p) = 2)
    (hbetti : c + A ≤ I + 2) :
    I - A + 1 = V_int + h - p ∧ c ≤ 1 + V_int + h - p := by
  omega

end Billiards.GridBilliards
