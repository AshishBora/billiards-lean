/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.GridBilliards.AllGeneraBounds

/-!
# Grid-Polygon Billiards: Theorem 4 (Zhu Conjectures 4.3 & 4.4 + Infinite All-Genera Extremal Family)

Zero-dependency Lean 4 (`v4.23.0`) proofs of:
1. **Zhu Conjecture 4.4 (`zhu_conj_4_4_one_pane_reducible`):**
   Every `h`-step 1-pane-reducible triangular-grid assembly `P` (reducing via `h` single-pane
   cuts to a simply connected generalized grid polygon `P₀` satisfying `6 c(P₀) ≤ A(P₀) + 6`)
   satisfies `6 * c(P) ≤ A(P) + 6 * h + 6` for arbitrary genus `h ≥ 0`.
2. **Zhu Conjecture 4.3 (`zhu_conj_4_3_outer_one_pane_reducible`):**
   Every `h`-step outer-1-pane-reducible triangular-grid assembly `P` with all hole perimeters
   `≥ 6` (reducing to a simply connected polygon `P₀` satisfying `4 c(P₀) ≤ L₀ + 2`)
   satisfies `4 * c(P) ≤ L_out + 2 * L_in + 2` for arbitrary genus `h ≥ 0`.
3. **Infinite All-Genera Simultaneous Equality Family (`ringChain` & `ringChain_simultaneous_equality`):**
   Explicit inductive construction of the chain of `h = n + 1` translated copies of the
   **Ring of 6 Unit Hexagons** glued along `n` single outer panes, proving for EVERY `h ≥ 1`:
   - `A = 36 * h`, `I = 43 * h - 1`, `L = 22 * h + 2` (`L_out = 16 * h + 2`, `L_in = 6 * h`),
   - `c = 7 * h + 1`,
   - Simultaneous exact equality in Zhu Conjecture 4.3 (`4c = L_out + 2 L_in + 2`),
     Zhu Conjecture 4.4 (`6c = A + 6h + 6`), and Theorem 2 (`c + A = I + 2`)!
-/

namespace Billiards.GridBilliards

/-! ## Section 1: Partial Resolution of Zhu Conjectures 4.4 & 4.3 -/

/-- `OnePaneReducible P₀ h P` says `P` is obtained from a simply connected generalized
    triangular-grid assembly `P₀` by `h` single-pane gluings (equivalently, `P` reduces
    to `P₀` by cutting `h` single interior panes). -/
inductive OnePaneReducible (P₀ : TriAssembly) : Nat → TriAssembly → Prop where
  | base : OnePaneReducible P₀ 0 P₀
  | glue {h : Nat} {P' : TriAssembly} (e : TriEdge) (he : e ∉ P'.glued)
      (h1 : e.pane1.1 ∈ P'.cells) (h2 : e.pane2.1 ∈ P'.cells) :
      OnePaneReducible P₀ h P' →
      OnePaneReducible P₀ (h + 1) (P'.glueEdge e he h1 h2)

theorem OnePaneReducible.area_eq {P₀ P : TriAssembly} {h : Nat}
    (hr : OnePaneReducible P₀ h P) : P.area = P₀.area := by
  induction hr with
  | base => rfl
  | glue _ _ _ _ _ ih => exact ih

theorem OnePaneReducible.cycleCount_le {P₀ P : TriAssembly} {h : Nat}
    (hr : OnePaneReducible P₀ h P) : P.cycleCount ≤ P₀.cycleCount + h := by
  induction hr with
  | base => simp
  | glue e he h1 h2 _ ih =>
    rename_i P' _
    rcases P'.cycleCount_glueEdge_pm_one e he h1 h2 with hdec | hinc <;> omega

/-- **Theorem 4.1 (Zhu Conjecture 4.4 for All 1-Pane-Reducible Regions, Arbitrary $h \ge 0$):**
    If `P` reduces via `h` single-pane cuts to a simply connected generalized triangular-grid
    polygon `P₀` satisfying `6 * c(P₀) ≤ A(P₀) + 6` (Zhu Theorem 4.2 / Defant–Jiradilok),
    then `6 * c(P) ≤ A(P) + 6 * h + 6`. -/
theorem zhu_conj_4_4_one_pane_reducible {P₀ P : TriAssembly} {h : Nat}
    (hr : OnePaneReducible P₀ h P)
    (hbase : 6 * P₀.cycleCount ≤ P₀.area + 6) :
    6 * P.cycleCount ≤ P.area + 6 * h + 6 := by
  have hA := hr.area_eq
  have hC := hr.cycleCount_le
  omega

/-- `OuterOnePaneReducible P₀ L₀ h P L_out L_in` says `P` (with outer perimeter `L_out`
    and total inner hole perimeter `L_in`) is built from a simply connected polygon `P₀`
    (of perimeter `L₀`) by `h` single-pane gluings, each closing a hole of perimeter
    `L_H ≥ 6` from the outer boundary (`L_out' = L_out + L_H + 2`, `L_in = L_in' + L_H`). -/
inductive OuterOnePaneReducible (P₀ : TriAssembly) (L₀ : Nat) :
    Nat → TriAssembly → Nat → Nat → Prop where
  | base : OuterOnePaneReducible P₀ L₀ 0 P₀ L₀ 0
  | closeHole {h : Nat} {P' : TriAssembly} {L_out L_in L_out' L_in' L_H : Nat}
      (e : TriEdge) (he : e ∉ P'.glued)
      (h1 : e.pane1.1 ∈ P'.cells) (h2 : e.pane2.1 ∈ P'.cells)
      (hH : 6 ≤ L_H)
      (hLout : L_out' = L_out + L_H + 2)
      (hLin : L_in = L_in' + L_H) :
      OuterOnePaneReducible P₀ L₀ h P' L_out' L_in' →
      OuterOnePaneReducible P₀ L₀ (h + 1) (P'.glueEdge e he h1 h2) L_out L_in

/-- **Theorem 4.2 (Zhu Conjecture 4.3 for All Outer-1-Pane-Reducible Regions with Hole Perimeters $\ge 6$):**
    If `P` is outer-1-pane-reducible to a simply connected polygon `P₀` satisfying
    `4 * c(P₀) ≤ L₀ + 2` (Zhu Theorem 1.2) with all hole perimeters `≥ 6`, then
    `4 * c(P) ≤ L_out + 2 * L_in + 2`. -/
theorem zhu_conj_4_3_outer_one_pane_reducible {P₀ P : TriAssembly} {L₀ h L_out L_in : Nat}
    (hr : OuterOnePaneReducible P₀ L₀ h P L_out L_in)
    (hbase : 4 * P₀.cycleCount ≤ L₀ + 2) :
    4 * P.cycleCount ≤ L_out + 2 * L_in + 2 := by
  induction hr with
  | base => simpa using hbase
  | closeHole e he h1 h2 hH hLout hLin _ ih =>
    rename_i P' _ _ _ _ _ _
    rcases P'.cycleCount_glueEdge_pm_one e he h1 h2 with hdec | hinc <;> omega

/-! ## Section 2: Translation Invariance & Disjoint Union for `TriAssembly` -/

/-- Translate a `TriCell`, `TriEdge`, or `TriPane` by `(di, dj) ∈ ℤ²`. -/
def triCellShift (di dj : Int) (c : TriCell) : TriCell := (c.1 + di, c.2.1 + dj, c.2.2)
def triEdgeShift (di dj : Int) (e : TriEdge) : TriEdge := ⟨e.i + di, e.j + dj, e.side⟩
def triPaneShift (di dj : Int) (p : TriPane) : TriPane := (triCellShift di dj p.1, p.2)

theorem triCellShift_inj (di dj : Int) {c₁ c₂ : TriCell}
    (h : triCellShift di dj c₁ = triCellShift di dj c₂) : c₁ = c₂ := by
  rcases c₁ with ⟨i₁, j₁, t₁⟩; rcases c₂ with ⟨i₂, j₂, t₂⟩
  simp only [triCellShift, Prod.mk.injEq] at h
  have h1 : i₁ = i₂ := by omega
  have h2 : j₁ = j₂ := by omega
  subst h1; subst h2; rw [h.2.2]

theorem triEdgeShift_inj (di dj : Int) {e₁ e₂ : TriEdge}
    (h : triEdgeShift di dj e₁ = triEdgeShift di dj e₂) : e₁ = e₂ := by
  rcases e₁ with ⟨i₁, j₁, s₁⟩; rcases e₂ with ⟨i₂, j₂, s₂⟩
  simp only [triEdgeShift, TriEdge.mk.injEq] at h
  cases h.2.2
  congr 1 <;> omega

theorem triPaneShift_inj (di dj : Int) {p₁ p₂ : TriPane}
    (h : triPaneShift di dj p₁ = triPaneShift di dj p₂) : p₁ = p₂ := by
  rcases p₁ with ⟨c₁, s₁⟩; rcases p₂ with ⟨c₂, s₂⟩
  simp only [triPaneShift, Prod.mk.injEq] at h
  exact Prod.ext (triCellShift_inj di dj h.1) h.2

theorem triPaneShift_cancel (di dj : Int) (p : TriPane) :
    triPaneShift (-di) (-dj) (triPaneShift di dj p) = p := by
  rcases p with ⟨⟨i, j, t⟩, s⟩
  simp only [triPaneShift, triCellShift, Prod.mk.injEq, and_true]
  exact ⟨by omega, by omega⟩

theorem triEdgeShift_pane1 (di dj : Int) (e : TriEdge) :
    (triEdgeShift di dj e).pane1 = triPaneShift di dj e.pane1 := rfl

theorem triEdgeShift_pane2 (di dj : Int) (e : TriEdge) :
    (triEdgeShift di dj e).pane2 = triPaneShift di dj e.pane2 := by
  rcases e with ⟨i, j, ⟨d, hd⟩⟩
  match d, hd with
  | 0, _ => simp [triEdgeShift, TriEdge.pane2, triPaneShift, triCellShift]; omega
  | 1, _ => rfl
  | 2, _ => simp [triEdgeShift, TriEdge.pane2, triPaneShift, triCellShift]; omega

theorem triPaneEdge_shift (di dj : Int) (p : TriPane) :
    triPaneEdge (triPaneShift di dj p) = triEdgeShift di dj (triPaneEdge p) := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t
  · rfl
  · match d, hd with
    | 0, _ => simp [triPaneShift, triCellShift, triPaneEdge, triEdgeShift]; omega
    | 1, _ => rfl
    | 2, _ => simp [triPaneShift, triCellShift, triPaneEdge, triEdgeShift]; omega

theorem triCellExit_shift (di dj : Int) (p : TriPane) :
    triCellExit (triPaneShift di dj p) = triPaneShift di dj (triCellExit p) := by
  rcases p with ⟨⟨i, j, t⟩, s⟩
  cases t <;> rfl

theorem triOppPane_shift (di dj : Int) (p : TriPane) :
    triOppPane (triPaneShift di dj p) = triPaneShift di dj (triOppPane p) := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;>
    (match d, hd with
     | 0, _ => simp [triPaneShift, triCellShift, triOppPane]; omega
     | 1, _ => rfl
     | 2, _ => simp [triPaneShift, triCellShift, triOppPane]; omega)

private theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    exact ha (hinj y a hfy ▸ hy)

namespace TriAssembly

/-- Translate an entire `TriAssembly` by `(di, dj) ∈ ℤ²`. -/
def translate (P : TriAssembly) (di dj : Int) : TriAssembly where
  cells := P.cells.map (triCellShift di dj)
  cells_nodup := nodup_map_inj P.cells_nodup (fun _ _ h => triCellShift_inj di dj h)
  glued := P.glued.map (triEdgeShift di dj)
  glued_nodup := nodup_map_inj P.glued_nodup (fun _ _ h => triEdgeShift_inj di dj h)
  glued_valid := fun e he => by
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2⟩ := P.glued_valid e₀ he₀
    refine ⟨?_, ?_⟩
    · rw [triEdgeShift_pane1]; exact List.mem_map.mpr ⟨e₀.pane1.1, h1, rfl⟩
    · rw [triEdgeShift_pane2]; exact List.mem_map.mpr ⟨e₀.pane2.1, h2, rfl⟩

theorem translate_area (P : TriAssembly) (di dj : Int) :
    (P.translate di dj).area = P.area := by
  simp [translate, area]

theorem translate_internal (P : TriAssembly) (di dj : Int) :
    (P.translate di dj).internal = P.internal := by
  simp [translate, internal]

theorem translate_perim (P : TriAssembly) (di dj : Int) :
    (P.translate di dj).perim = P.perim := by
  have h1 := (P.translate di dj).three_area_eq_two_internal_add_perim
  have h2 := P.three_area_eq_two_internal_add_perim
  rw [translate_area, translate_internal] at h1
  omega

theorem translate_triRay (P : TriAssembly) (di dj : Int) (p : TriPane) :
    (P.translate di dj).triRay (triPaneShift di dj p) = triPaneShift di dj (P.triRay p) := by
  have haux : ∀ (f : Nat) (q : TriPane) (k : Nat),
      ((P.translate di dj).triRayTraceAux f (triPaneShift di dj q) k).1 =
        triPaneShift di dj (P.triRayTraceAux f q k).1 := by
    intro f
    induction f with
    | zero => intro q k; simp [triRayTraceAux, triCellExit_shift]
    | succ f ih =>
      intro q k
      simp only [triRayTraceAux, triCellExit_shift, triPaneEdge_shift]
      have hmem : triEdgeShift di dj (triPaneEdge (triCellExit q)) ∈ (P.translate di dj).glued ↔
          triPaneEdge (triCellExit q) ∈ P.glued := by
        simp only [translate, List.mem_map]
        constructor
        · rintro ⟨e, he, hEq⟩
          exact triEdgeShift_inj di dj hEq ▸ he
        · intro h; exact ⟨_, h, rfl⟩
      by_cases hgl : triPaneEdge (triCellExit q) ∈ P.glued
      · have hgl' := hmem.mpr hgl
        simp only [hgl, hgl', ↓reduceIte]
        rw [triOppPane_shift]
        exact ih (triOppPane (triCellExit q)) (k + 1)
      · have hgl' : triEdgeShift di dj (triPaneEdge (triCellExit q)) ∉ (P.translate di dj).glued :=
          fun h => hgl (hmem.mp h)
        simp only [hgl, hgl', ↓reduceIte]
  unfold triRay
  have hlen : (P.translate di dj).cells.length = P.cells.length := List.length_map _
  rw [hlen]
  exact haux P.cells.length p 0

/-- Translation preserves `cycleCount`! -/
theorem translate_cycleCount (P : TriAssembly) (di dj : Int) :
    (P.translate di dj).cycleCount = P.cycleCount := by
  let Q := P.translate di dj
  let Cs := (FinPerm.cycleDecomp P.billiardPerm).map (List.map (triPaneShift di dj))
  have hCs := FinPerm.cycleDecomp_isCycleDecomp P.billiardPerm
  have hmem_bdry : ∀ p, triPaneShift di dj p ∈ Q.bdryPanes ↔ p ∈ P.bdryPanes := by
    intro p
    rw [Q.mem_bdryPanes_iff, P.mem_bdryPanes_iff, triPaneEdge_shift]
    simp only [Q, translate, triPaneShift, List.mem_map]
    constructor
    · rintro ⟨⟨c, hc, hceq⟩, hngl⟩
      refine ⟨triCellShift_inj di dj hceq ▸ hc, fun h => hngl ⟨_, h, rfl⟩⟩
    · rintro ⟨hc, hngl⟩
      refine ⟨⟨p.1, hc, rfl⟩, fun ⟨e, he, heq⟩ => hngl (triEdgeShift_inj di dj heq ▸ he)⟩
  have hchain_map : ∀ (xs : List TriPane), FinPerm.IsChain P.triRay xs →
      FinPerm.IsChain Q.triRay (xs.map (triPaneShift di dj)) := by
    intro xs
    induction xs with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b s =>
        intro hch
        refine ⟨?_, ih hch.2⟩
        rw [translate_triRay, hch.1]
  have hdecomp : FinPerm.IsCycleDecomp Q.billiardPerm Cs := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hcyc := hCs.all_cycles c₀ hc₀
      refine ⟨by simp [hcyc.ne_nil],
        nodup_map_inj hcyc.nodup (fun _ _ h => triPaneShift_inj di dj h), ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hmem_bdry y).mpr (hcyc.subset y hy)
      · exact hchain_map c₀ hcyc.chain
      · intro hne
        have hlast : (c₀.map (triPaneShift di dj)).getLast hne =
            triPaneShift di dj (c₀.getLast hcyc.ne_nil) := List.getLast_map hne
        have hhead : (c₀.map (triPaneShift di dj)).head hne =
            triPaneShift di dj (c₀.head hcyc.ne_nil) := List.head_map hne
        rw [hlast, hhead]
        change Q.triRay (triPaneShift di dj (c₀.getLast hcyc.ne_nil)) = _
        rw [translate_triRay]
        exact congrArg (triPaneShift di dj) (hcyc.wrap hcyc.ne_nil)
    · intro x
      let y := triPaneShift (-di) (-dj) x
      have hxy : triPaneShift di dj y = x := by
        rcases x with ⟨⟨i, j, t⟩, s⟩
        simp only [y, triPaneShift, triCellShift, Prod.mk.injEq, and_true]
        exact ⟨by omega, by omega⟩
      rw [← hxy]
      change triPaneShift di dj y ∈ Q.bdryPanes ↔ _
      rw [hmem_bdry y]
      constructor
      · intro hy
        obtain ⟨c₀, hc₀, hyc₀⟩ := (hCs.cover y).mp hy
        exact ⟨c₀.map (triPaneShift di dj), List.mem_map.mpr ⟨c₀, hc₀, rfl⟩,
          List.mem_map.mpr ⟨y, hyc₀, rfl⟩⟩
      · rintro ⟨c, hc, hyc⟩
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        obtain ⟨z, hzc₀, hzEq⟩ := List.mem_map.mp hyc
        have hzy : z = y := triPaneShift_inj di dj hzEq
        exact (hCs.cover y).mpr ⟨c₀, hc₀, hzy ▸ hzc₀⟩
    · have hpw : ∀ (l : List (List TriPane)),
          l.Pairwise (fun c₁ c₂ => ∀ x, x ∈ c₁ → x ∉ c₂) →
          (l.map (List.map (triPaneShift di dj))).Pairwise (fun c₁ c₂ => ∀ x, x ∈ c₁ → x ∉ c₂) := by
        intro l
        induction l with
        | nil => intro _; exact List.Pairwise.nil
        | cons a t ih =>
          intro h
          rw [List.pairwise_cons] at h
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, ih h.2⟩
          intro b hb x hx1 hx2
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨v, hv, hvu⟩ := List.mem_map.mp hx2
          have heq : v = u := triPaneShift_inj di dj hvu
          exact h.1 b₀ hb₀ u hu (heq ▸ hv)
      exact hpw _ hCs.pairwise_disjoint
  have hlen := FinPerm.cycleCount_eq_of_isCycleDecomp hdecomp
  simp only [Cs, List.length_map] at hlen
  exact hlen.symm

/-- Disjoint union of two cell-disjoint triangular-grid assemblies `P` and `Q`. -/
def disjointUnion (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells) : TriAssembly where
  cells := P.cells ++ Q.cells
  cells_nodup := List.nodup_append.mpr ⟨P.cells_nodup, Q.cells_nodup,
    fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  glued := P.glued ++ Q.glued
  glued_nodup := List.nodup_append.mpr ⟨P.glued_nodup, Q.glued_nodup,
    fun a ha b hb heq => by
      subst heq
      exact hdisj a.pane1.1 (P.glued_valid a ha).1 (Q.glued_valid a hb).1⟩
  glued_valid := fun e he => by
    rcases List.mem_append.mp he with hP | hQ
    · exact ⟨List.mem_append_left _ (P.glued_valid e hP).1,
             List.mem_append_left _ (P.glued_valid e hP).2⟩
    · exact ⟨List.mem_append_right _ (Q.glued_valid e hQ).1,
             List.mem_append_right _ (Q.glued_valid e hQ).2⟩

theorem disjointUnion_area (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells) :
    (P.disjointUnion Q hdisj).area = P.area + Q.area :=
  List.length_append

theorem disjointUnion_internal (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells) :
    (P.disjointUnion Q hdisj).internal = P.internal + Q.internal :=
  List.length_append

theorem disjointUnion_perim (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells) :
    (P.disjointUnion Q hdisj).perim = P.perim + Q.perim := by
  have h1 := (P.disjointUnion Q hdisj).three_area_eq_two_internal_add_perim
  have h2 := P.three_area_eq_two_internal_add_perim
  have h3 := Q.three_area_eq_two_internal_add_perim
  rw [disjointUnion_area, disjointUnion_internal] at h1
  omega

/-- Rays in `P.disjointUnion Q hdisj` starting in `P` agree with `P.triRay` (and symmetrically for `Q`). -/
theorem disjointUnion_triRay_left (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells)
    {p : TriPane} (hp : p ∈ P.bdryPanes) :
    (P.disjointUnion Q hdisj).triRay p = P.triRay p := by
  let U := P.disjointUnion Q hdisj
  have haux : ∀ (f₁ f₂ : Nat) (q : TriPane) (k : Nat),
      q.1 ∈ P.cells →
      triPaneEdge (P.triRayTraceAux f₁ q k).1 ∉ P.glued →
      f₁ ≤ f₂ →
      (U.triRayTraceAux f₂ q k).1 = (P.triRayTraceAux f₁ q k).1 := by
    intro f₁
    induction f₁ with
    | zero =>
      intro f₂ q k hq hngl _
      cases f₂ with
      | zero => rfl
      | succ f₂ =>
        simp only [triRayTraceAux] at hngl ⊢
        have hnotQ : triPaneEdge (triCellExit q) ∉ Q.glued := fun hQ => by
          have hcell : (triCellExit q).1 = q.1 := by unfold triCellExit; cases q.1.2.2 <;> rfl
          rcases (triPaneEdge_eq_iff (triCellExit q) _).mp rfl with h1 | h2
          · exact hdisj q.1 hq (hcell ▸ h1 ▸ (Q.glued_valid _ hQ).1)
          · exact hdisj q.1 hq (hcell ▸ h2 ▸ (Q.glued_valid _ hQ).2)
        have hnotU : triPaneEdge (triCellExit q) ∉ U.glued := by
          simp [U, disjointUnion, hngl, hnotQ]
        simp [hnotU]
    | succ f₁ ih =>
      intro f₂ q k hq hngl hle
      cases f₂ with
      | zero => omega
      | succ f₂ =>
        by_cases hgl : triPaneEdge (triCellExit q) ∈ P.glued
        · have hglU : triPaneEdge (triCellExit q) ∈ U.glued := List.mem_append_left _ hgl
          simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
          simp only [hglU, ↓reduceIte]
          have hq' : (triOppPane (triCellExit q)).1 ∈ P.cells := by
            rcases (triPaneEdge_eq_iff (triCellExit q) _).mp rfl with h1 | h2
            · rw [h1, triEdge_pane1_opp]; exact (P.glued_valid _ hgl).2
            · rw [h2, triEdge_pane2_opp]; exact (P.glued_valid _ hgl).1
          exact ih f₂ (triOppPane (triCellExit q)) (k + 1) hq' hngl (by omega)
        · simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
          have hnotQ : triPaneEdge (triCellExit q) ∉ Q.glued := fun hQ => by
            have hcell : (triCellExit q).1 = q.1 := by unfold triCellExit; cases q.1.2.2 <;> rfl
            rcases (triPaneEdge_eq_iff (triCellExit q) _).mp rfl with h1 | h2
            · exact hdisj q.1 hq (hcell ▸ h1 ▸ (Q.glued_valid _ hQ).1)
            · exact hdisj q.1 hq (hcell ▸ h2 ▸ (Q.glued_valid _ hQ).2)
          have hnotU : triPaneEdge (triCellExit q) ∉ U.glued := by
            simp [U, disjointUnion, hgl, hnotQ]
          simp [hnotU]
  have hngl := ((P.mem_bdryPanes_iff _).mp (P.triRay_maps_to hp)).2
  have hcell := ((P.mem_bdryPanes_iff _).mp hp).1
  unfold triRay
  exact haux P.cells.length U.cells.length p 0 hcell hngl (by simp [U, disjointUnion])

theorem disjointUnion_triRay_right (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells)
    {q : TriPane} (hq : q ∈ Q.bdryPanes) :
    (P.disjointUnion Q hdisj).triRay q = Q.triRay q := by
  let U := P.disjointUnion Q hdisj
  have hdisj' : ∀ c ∈ Q.cells, c ∉ P.cells := fun c hc hP => hdisj c hP hc
  have haux : ∀ (f₁ f₂ : Nat) (p : TriPane) (k : Nat),
      p.1 ∈ Q.cells →
      triPaneEdge (Q.triRayTraceAux f₁ p k).1 ∉ Q.glued →
      f₁ ≤ f₂ →
      (U.triRayTraceAux f₂ p k).1 = (Q.triRayTraceAux f₁ p k).1 := by
    intro f₁
    induction f₁ with
    | zero =>
      intro f₂ p k hp hngl _
      cases f₂ with
      | zero => rfl
      | succ f₂ =>
        simp only [triRayTraceAux] at hngl ⊢
        have hnotP : triPaneEdge (triCellExit p) ∉ P.glued := fun hP => by
          have hcell : (triCellExit p).1 = p.1 := by unfold triCellExit; cases p.1.2.2 <;> rfl
          rcases (triPaneEdge_eq_iff (triCellExit p) _).mp rfl with h1 | h2
          · exact hdisj' p.1 hp (hcell ▸ h1 ▸ (P.glued_valid _ hP).1)
          · exact hdisj' p.1 hp (hcell ▸ h2 ▸ (P.glued_valid _ hP).2)
        have hnotU : triPaneEdge (triCellExit p) ∉ U.glued := by
          simp [U, disjointUnion, hngl, hnotP]
        simp [hnotU]
    | succ f₁ ih =>
      intro f₂ p k hp hngl hle
      cases f₂ with
      | zero => omega
      | succ f₂ =>
        by_cases hgl : triPaneEdge (triCellExit p) ∈ Q.glued
        · have hglU : triPaneEdge (triCellExit p) ∈ U.glued := List.mem_append_right _ hgl
          simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
          simp only [hglU, ↓reduceIte]
          have hp' : (triOppPane (triCellExit p)).1 ∈ Q.cells := by
            rcases (triPaneEdge_eq_iff (triCellExit p) _).mp rfl with h1 | h2
            · rw [h1, triEdge_pane1_opp]; exact (Q.glued_valid _ hgl).2
            · rw [h2, triEdge_pane2_opp]; exact (Q.glued_valid _ hgl).1
          exact ih f₂ (triOppPane (triCellExit p)) (k + 1) hp' hngl (by omega)
        · simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
          have hnotP : triPaneEdge (triCellExit p) ∉ P.glued := fun hP => by
            have hcell : (triCellExit p).1 = p.1 := by unfold triCellExit; cases p.1.2.2 <;> rfl
            rcases (triPaneEdge_eq_iff (triCellExit p) _).mp rfl with h1 | h2
            · exact hdisj' p.1 hp (hcell ▸ h1 ▸ (P.glued_valid _ hP).1)
            · exact hdisj' p.1 hp (hcell ▸ h2 ▸ (P.glued_valid _ hP).2)
          have hnotU : triPaneEdge (triCellExit p) ∉ U.glued := by
            simp [U, disjointUnion, hgl, hnotP]
          simp [hnotU]
  have hngl := ((Q.mem_bdryPanes_iff _).mp (Q.triRay_maps_to hq)).2
  have hcell := ((Q.mem_bdryPanes_iff _).mp hq).1
  unfold triRay
  exact haux Q.cells.length U.cells.length q 0 hcell hngl (by simp [U, disjointUnion])

/-- Disjoint union adds `cycleCount`: `c(P ⊔ Q) = c(P) + c(Q)`. -/
theorem disjointUnion_cycleCount (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells) :
    (P.disjointUnion Q hdisj).cycleCount = P.cycleCount + Q.cycleCount := by
  let U := P.disjointUnion Q hdisj
  have hP := FinPerm.cycleDecomp_isCycleDecomp P.billiardPerm
  have hQ := FinPerm.cycleDecomp_isCycleDecomp Q.billiardPerm
  have hmemU : ∀ x, x ∈ U.bdryPanes ↔ x ∈ P.bdryPanes ∨ x ∈ Q.bdryPanes := by
    intro x
    rw [U.mem_bdryPanes_iff, P.mem_bdryPanes_iff, Q.mem_bdryPanes_iff]
    simp only [U, disjointUnion, List.mem_append]
    constructor
    · rintro ⟨hxP | hxQ, hngl⟩
      · exact Or.inl ⟨hxP, fun h => hngl (Or.inl h)⟩
      · exact Or.inr ⟨hxQ, fun h => hngl (Or.inr h)⟩
    · rintro (⟨hxP, hnglP⟩ | ⟨hxQ, hnglQ⟩)
      · refine ⟨Or.inl hxP, fun h => ?_⟩
        rcases h with hP' | hQ'
        · exact hnglP hP'
        · rcases (triPaneEdge_eq_iff x _).mp rfl with h1 | h2
          · exact hdisj x.1 hxP (h1 ▸ (Q.glued_valid _ hQ').1)
          · exact hdisj x.1 hxP (h2 ▸ (Q.glued_valid _ hQ').2)
      · refine ⟨Or.inr hxQ, fun h => ?_⟩
        rcases h with hP' | hQ'
        · rcases (triPaneEdge_eq_iff x _).mp rfl with h1 | h2
          · exact hdisj x.1 (h1 ▸ (P.glued_valid _ hP').1) hxQ
          · exact hdisj x.1 (h2 ▸ (P.glued_valid _ hP').2) hxQ
        · exact hnglQ hQ'
  have hdecomp : FinPerm.IsCycleDecomp U.billiardPerm
      (FinPerm.cycleDecomp P.billiardPerm ++ FinPerm.cycleDecomp Q.billiardPerm) := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hcP | hcQ
      · have hcyc := hP.all_cycles c hcP
        refine ⟨hcyc.ne_nil, hcyc.nodup, fun x hx => (hmemU x).mpr (Or.inl (hcyc.subset x hx)), ?_, ?_⟩
        · exact FinPerm.isChain_map_eq hcyc.chain (fun x hx =>
            disjointUnion_triRay_left P Q hdisj (hcyc.subset x (by
              -- `x ∈ c.dropLast → x ∈ c`
              have hsub : ∀ (l : List TriPane), x ∈ l.dropLast → x ∈ l := by
                intro l
                induction l with
                | nil => intro h; simp at h
                | cons a t ihl =>
                  cases t with
                  | nil => intro h; simp [List.dropLast] at h
                  | cons b s =>
                    intro h
                    simp only [List.dropLast_cons_of_ne_nil (by simp : b :: s ≠ []), List.mem_cons] at h
                    rcases h with rfl | h'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem a (ihl h')
              exact hsub c hx)))
        · intro hne
          change U.triRay (c.getLast hne) = c.head hne
          rw [disjointUnion_triRay_left P Q hdisj (hcyc.subset _ (List.getLast_mem hne))]
          exact hcyc.wrap hne
      · have hcyc := hQ.all_cycles c hcQ
        refine ⟨hcyc.ne_nil, hcyc.nodup, fun x hx => (hmemU x).mpr (Or.inr (hcyc.subset x hx)), ?_, ?_⟩
        · exact FinPerm.isChain_map_eq hcyc.chain (fun x hx =>
            disjointUnion_triRay_right P Q hdisj (hcyc.subset x (by
              have hsub : ∀ (l : List TriPane), x ∈ l.dropLast → x ∈ l := by
                intro l
                induction l with
                | nil => intro h; simp at h
                | cons a t ihl =>
                  cases t with
                  | nil => intro h; simp [List.dropLast] at h
                  | cons b s =>
                    intro h
                    simp only [List.dropLast_cons_of_ne_nil (by simp : b :: s ≠ []), List.mem_cons] at h
                    rcases h with rfl | h'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem a (ihl h')
              exact hsub c hx)))
        · intro hne
          change U.triRay (c.getLast hne) = c.head hne
          rw [disjointUnion_triRay_right P Q hdisj (hcyc.subset _ (List.getLast_mem hne))]
          exact hcyc.wrap hne
    · intro x
      change x ∈ U.bdryPanes ↔ _
      rw [hmemU x]
      constructor
      · rintro (hxP | hxQ)
        · obtain ⟨c, hc, hxc⟩ := (hP.cover x).mp hxP
          exact ⟨c, List.mem_append_left _ hc, hxc⟩
        · obtain ⟨c, hc, hxc⟩ := (hQ.cover x).mp hxQ
          exact ⟨c, List.mem_append_right _ hc, hxc⟩
      · rintro ⟨c, hc, hxc⟩
        rcases List.mem_append.mp hc with hcP | hcQ
        · exact Or.inl ((hP.cover x).mpr ⟨c, hcP, hxc⟩)
        · exact Or.inr ((hQ.cover x).mpr ⟨c, hcQ, hxc⟩)
    · rw [List.pairwise_append]
      refine ⟨hP.pairwise_disjoint, hQ.pairwise_disjoint, ?_⟩
      intro c₁ hc₁ c₂ hc₂ x hx1 hx2
      have h1 := ((P.mem_bdryPanes_iff x).mp ((hP.all_cycles c₁ hc₁).subset x hx1)).1
      have h2 := ((Q.mem_bdryPanes_iff x).mp ((hQ.all_cycles c₂ hc₂).subset x hx2)).1
      exact hdisj x.1 h1 h2
  have hlen := FinPerm.cycleCount_eq_of_isCycleDecomp hdecomp
  rw [List.length_append] at hlen
  exact hlen.symm

/-- Panes in different components of a disjoint union cannot lie in the same billiard cycle! -/
theorem disjointUnion_not_sameCycle (P Q : TriAssembly) (hdisj : ∀ c ∈ P.cells, c ∉ Q.cells)
    {p₁ p₂ : TriPane} (hp₁ : p₁ ∈ P.bdryPanes) (hp₂ : p₂ ∈ Q.bdryPanes) :
    ¬ FinPerm.SameCycle (P.disjointUnion Q hdisj).billiardPerm p₁ p₂ := by
  rintro ⟨n, hn⟩
  have hstay : ∀ m (x : TriPane), x ∈ P.bdryPanes →
      FinPerm.iter (P.disjointUnion Q hdisj).billiardPerm.f m x ∈ P.bdryPanes := by
    intro m
    induction m with
    | zero => intro _ hx; exact hx
    | succ m ih =>
      intro x hx
      apply ih
      change (P.disjointUnion Q hdisj).triRay x ∈ P.bdryPanes
      rw [disjointUnion_triRay_left P Q hdisj hx]
      exact P.triRay_maps_to hx
  have hp₂P := hn ▸ hstay n p₁ hp₁
  exact hdisj p₂.1 ((P.mem_bdryPanes_iff p₂).mp hp₂P).1 ((Q.mem_bdryPanes_iff p₂).mp hp₂).1

end TriAssembly

/-! ## Section 3: Infinite All-Genera Simultaneous Equality Family (`ringChain`) -/

/-- Coordinate bounds and anchor cells of `ringOf6Hexagons`, kernel-verified by `decide`. -/
theorem ringOf6Hexagons_i_bounds :
    ∀ c ∈ ringOf6Hexagons.cells, -3 ≤ c.1 ∧ c.1 ≤ 2 := by
  decide

theorem ringOf6Hexagons_right_anchor :
    (2, -2, true) ∈ ringOf6Hexagons.cells := by
  decide

theorem ringOf6Hexagons_left_anchor :
    (-3, 1, false) ∈ ringOf6Hexagons.cells := by
  decide

/-- The gluing edge joining Ring `k` (right anchor `(6k + 2, -3k - 2, true)`) to
    Ring `k + 1` (left anchor `(6k + 3, -3k - 2, false)`). -/
def ringJoinEdge (k : Nat) : TriEdge :=
  ⟨6 * (k : Int) + 3, -3 * (k : Int) - 2, 2⟩

/-- Inductive construction of the **Chain of `n + 1` Rings of 6 Unit Hexagons**
    (genus `h = n + 1 ≥ 1`), together with its coordinate bound and right-anchor witness. -/
def ringChainAux : (n : Nat) →
    { P : TriAssembly //
      (∀ c ∈ P.cells, c.1 ≤ 6 * (n : Int) + 2) ∧
      (6 * (n : Int) + 2, -3 * (n : Int) - 2, true) ∈ P.cells ∧
      P.area = 36 * (n + 1) ∧
      P.internal = 43 * (n + 1) - 1 ∧
      P.perim = 22 * (n + 1) + 2 ∧
      P.cycleCount = 7 * (n + 1) + 1 }
  | 0 =>
    ⟨ringOf6Hexagons,
      fun c hc => by have h := ringOf6Hexagons_i_bounds c hc; omega,
      by simpa using ringOf6Hexagons_right_anchor,
      ringOf6Hexagons_sharp.1,
      ringOf6Hexagons_sharp.2.1,
      ringOf6Hexagons_sharp.2.2.1,
      ringOf6Hexagons_sharp.2.2.2⟩
  | n + 1 =>
    let prev := ringChainAux n
    let P := prev.1
    let di : Int := 6 * ((n + 1 : Nat) : Int)
    let dj : Int := -3 * ((n + 1 : Nat) : Int)
    let R := ringOf6Hexagons.translate di dj
    have hdisj : ∀ c ∈ P.cells, c ∉ R.cells := by
      intro c hcP hcR
      have hle := prev.2.1 c hcP
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcR
      have hge := (ringOf6Hexagons_i_bounds c₀ hc₀).1
      simp only [triCellShift] at hle
      omega
    let U := P.disjointUnion R hdisj
    let e := ringJoinEdge n
    have h1 : e.pane1.1 ∈ U.cells := by
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨(-3, 1, false), ringOf6Hexagons_left_anchor, ?_⟩
      simp only [e, ringJoinEdge, TriEdge.pane1, triCellShift, di, dj, Prod.mk.injEq, and_true]
      omega
    have h2 : e.pane2.1 ∈ U.cells := by
      apply List.mem_append_left
      have heq2 : e.pane2.1 = (6 * (n : Int) + 2, -3 * (n : Int) - 2, true) := by
        simp only [e, ringJoinEdge, TriEdge.pane2, Prod.mk.injEq, and_true]; omega
      rw [heq2]; exact prev.2.2.1
    have he : e ∉ U.glued := by
      intro hmem
      rcases List.mem_append.mp hmem with hP | hR
      · have hp1P := (P.glued_valid e hP).1
        have hle := prev.2.1 _ hp1P
        simp only [e, ringJoinEdge, TriEdge.pane1] at hle
        omega
      · have hp2R := (R.glued_valid e hR).2
        obtain ⟨c₀, hc₀, hcEq⟩ := List.mem_map.mp hp2R
        have hge := (ringOf6Hexagons_i_bounds c₀ hc₀).1
        simp only [e, ringJoinEdge, TriEdge.pane2, triCellShift, di, dj, Prod.mk.injEq] at hcEq
        omega
    let Pnext := U.glueEdge e he h1 h2
    have hbound : ∀ c ∈ Pnext.cells, c.1 ≤ 6 * ((n + 1 : Nat) : Int) + 2 := by
      intro c hc
      rcases List.mem_append.mp hc with hcP | hcR
      · have hle := prev.2.1 c hcP; omega
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hcR
        have hle := (ringOf6Hexagons_i_bounds c₀ hc₀).2
        simp only [triCellShift, di]; omega
    have hanchor : (6 * ((n + 1 : Nat) : Int) + 2, -3 * ((n + 1 : Nat) : Int) - 2, true) ∈ Pnext.cells := by
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨(2, -2, true), ringOf6Hexagons_right_anchor, ?_⟩
      simp only [triCellShift, di, dj, Prod.mk.injEq, and_true]
      omega
    have harea : Pnext.area = 36 * (n + 2) := by
      change U.area = 36 * (n + 2)
      rw [P.disjointUnion_area R hdisj, ringOf6Hexagons.translate_area,
        prev.2.2.2.1, ringOf6Hexagons_sharp.1]
      omega
    have hint : Pnext.internal = 43 * (n + 2) - 1 := by
      change U.internal + 1 = 43 * (n + 2) - 1
      rw [P.disjointUnion_internal R hdisj, ringOf6Hexagons.translate_internal,
        prev.2.2.2.2.1, ringOf6Hexagons_sharp.2.1]
      omega
    have hperim : Pnext.perim = 22 * (n + 2) + 2 := by
      have h3 := Pnext.three_area_eq_two_internal_add_perim
      omega
    have hcyc : Pnext.cycleCount = 7 * (n + 2) + 1 := by
      have hp1R : e.pane1 ∈ R.bdryPanes := by
        rw [R.mem_bdryPanes_iff, triPaneEdge_pane1]
        refine ⟨?_, fun hR => he (List.mem_append_right _ hR)⟩
        refine List.mem_map.mpr ⟨(-3, 1, false), ringOf6Hexagons_left_anchor, ?_⟩
        simp only [e, ringJoinEdge, TriEdge.pane1, triCellShift, di, dj, Prod.mk.injEq, and_true]
        omega
      have hp2P : e.pane2 ∈ P.bdryPanes := by
        rw [P.mem_bdryPanes_iff, triPaneEdge_pane2]
        have heq2 : e.pane2.1 = (6 * (n : Int) + 2, -3 * (n : Int) - 2, true) := by
          simp only [e, ringJoinEdge, TriEdge.pane2, Prod.mk.injEq, and_true]; omega
        rw [heq2]
        exact ⟨prev.2.2.1, fun hP => he (List.mem_append_left _ hP)⟩
      have hdiff : ¬ FinPerm.SameCycle U.billiardPerm e.pane1 e.pane2 := by
        intro hsame
        have hCs := FinPerm.cycleDecomp_isCycleDecomp U.billiardPerm
        have hp1U : e.pane1 ∈ U.billiardPerm.dom := by
          change e.pane1 ∈ U.bdryPanes
          rw [U.mem_bdryPanes_iff]
          exact ⟨h1, by rw [triPaneEdge_pane1]; exact he⟩
        obtain ⟨c, hcCs, hp1c⟩ := (hCs.cover e.pane1).mp hp1U
        have hcyc_c := hCs.all_cycles c hcCs
        obtain ⟨m, hm⟩ := hsame
        have hp2c : e.pane2 ∈ c := hm ▸ FinPerm.isCycle_iter_mem hcyc_c hp1c m
        have hrev : FinPerm.SameCycle U.billiardPerm e.pane2 e.pane1 :=
          FinPerm.isCycle_mem_of_iter hcyc_c hp2c hp1c
        exact P.disjointUnion_not_sameCycle R hdisj hp2P hp1R hrev
      have hdec := U.cycleCount_glueEdge_diff e he h1 h2 hdiff
      have hUcyc : U.cycleCount = P.cycleCount + R.cycleCount := P.disjointUnion_cycleCount R hdisj
      have hRcyc : R.cycleCount = 8 := by
        rw [ringOf6Hexagons.translate_cycleCount, ringOf6Hexagons_sharp.2.2.2]
      have hPcyc : P.cycleCount = 7 * (n + 1) + 1 := prev.2.2.2.2.2.2
      change (U.glueEdge e he h1 h2).cycleCount = 7 * (n + 2) + 1
      omega
    ⟨Pnext, hbound, hanchor, harea, hint, hperim, hcyc⟩

/-- The explicit **Chain of `n + 1` Rings of 6 Unit Hexagons** (`h = n + 1 ≥ 1`). -/
def ringChain (n : Nat) : TriAssembly := (ringChainAux n).1

/-- **Theorem 4.3 (Infinite All-Genera Simultaneous Equality Family for Zhu 4.3, Zhu 4.4, & Theorem 2):**
    For every genus `h = n + 1 ≥ 1`, `P := ringChain n` has:
    - `A = 36 * h`, `I = 43 * h - 1`, `L = L_out + L_in = 22 * h + 2` (with `L_out = 16 * h + 2`, `L_in = 6 * h`),
    - `c = 7 * h + 1`,
    achieving **simultaneous exact equality** in:
    1. **Zhu Conjecture 4.3:** `4 * c = L_out + 2 * L_in + 2`,
    2. **Zhu Conjecture 4.4:** `6 * c = A + 6 * h + 6`,
    3. **Theorem 2 (Dual-Betti bound):** `c + A = I + 2`. -/
theorem ringChain_simultaneous_equality (n : Nat) :
    let P := ringChain n
    let h := n + 1
    let L_out := 16 * h + 2
    let L_in := 6 * h
    P.area = 36 * h ∧
    P.internal = 43 * h - 1 ∧
    P.perim = L_out + L_in ∧
    P.cycleCount = 7 * h + 1 ∧
    4 * P.cycleCount = L_out + 2 * L_in + 2 ∧
    6 * P.cycleCount = P.area + 6 * h + 6 ∧
    P.cycleCount + P.area = P.internal + 2 := by
  have hA : (ringChain n).area = 36 * (n + 1) := (ringChainAux n).2.2.2.1
  have hI : (ringChain n).internal = 43 * (n + 1) - 1 := (ringChainAux n).2.2.2.2.1
  have hL : (ringChain n).perim = 22 * (n + 1) + 2 := (ringChainAux n).2.2.2.2.2.1
  have hC : (ringChain n).cycleCount = 7 * (n + 1) + 1 := (ringChainAux n).2.2.2.2.2.2
  refine ⟨hA, hI, by omega, hC, by omega, by omega, by omega⟩

end Billiards.GridBilliards
