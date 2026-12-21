/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/

/-!
# Grid-Polygon Billiards: Foundational Definitions & Lemma 1

Zero-dependency Lean 4 (`v4.23.0`) formalization of:
1. Finite permutations `FinPerm α` on a `Nodup` domain, computable cycle decomposition
   `cycleDecomp` / `cycleCount`, uniqueness of cycle count across all valid cycle
   decompositions, and **Lemma 1 (Single-Pane Gluing–Transposition Principle)**:
   gluing two distinct elements `b₁, b₂` with `π(b₁) ≠ b₂`, `π(b₂) ≠ b₁`, `π(b₁) ≠ b₁`,
   `π(b₂) ≠ b₂` decreases `cycleCount` by `1` if `b₁, b₂` lie in distinct cycles and
   increases `cycleCount` by `1` if `b₁, b₂` lie in the same cycle.
2. **Square-grid billiard assemblies** (`SqAssembly`, $\mathcal{G}_4$, $45^\circ$
   midpoint-to-midpoint reflections on checkerboard-colored unit squares), including
   the $\mathbb{Z}^2$ midpoint-monotonicity proof of the **No-Interior-Loop Property**
   and the exact single-pane gluing correspondence with `gluePerm`.
3. **Triangular-grid billiard assemblies** (`TriAssembly`, $\mathcal{G}_3$, $60^\circ$
   midpoint-to-midpoint reflections on upward $\triangle$ and downward $\nabla$ unit
   triangles), including the $\mathbb{Z}^2$ midpoint-monotonicity proof of the
   **No-Interior-Loop Property** and the exact single-pane gluing correspondence with
   `gluePerm`.
-/

namespace Billiards.GridBilliards

/-! ### Minimal Zero-Dependency List Helpers -/

section ListHelpers

private theorem getLast_append_singleton_aux {α : Type} (l : List α) (x : α)
    (h : l ++ [x] ≠ []) : (l ++ [x]).getLast h = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht : t ++ [x] ≠ [] := by simp
    show (a :: (t ++ [x])).getLast h = x
    rw [List.getLast_cons ht]
    exact ih ht

private theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α}
    (hnd : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    cases hxa : (x == a)
    · rw [List.erase_cons, hxa]
      rintro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp at hxa
      · exact ih hxs hmem'
    · rw [List.erase_cons, hxa]
      have heq : x = a := eq_of_beq hxa
      exact heq ▸ hx

private theorem mem_of_mem_dropLast_aux {α : Type} {l : List α} {x : α}
    (h : x ∈ l.dropLast) : x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp [List.dropLast] at h
    | cons b s =>
      simp only [List.dropLast_cons_of_ne_nil (by simp : b :: s ≠ []), List.mem_cons] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih h')

private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have heq := hinj y (List.mem_cons_of_mem a hy) a (by simp) hfy
    exact ha (heq ▸ hy)

private theorem pairwise_ne_mem {α : Type} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) (hsym : ∀ u v, R u v → R v u)
    {u v : α} (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) : R u v := by
  induction l with
  | nil => simp at hu
  | cons w ws ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.mem_cons] at hu hv
    rcases hu with rfl | hu' <;> rcases hv with rfl | hv'
    · exact absurd rfl hne
    · exact hl.1 v hv'
    · exact hsym v u (hl.1 u hu')
    · exact ih hl.2 hu' hv'

theorem length_le_of_inj_map {β γ : Type} [DecidableEq γ]
    (l₁ : List β) (l₂ : List γ) (hnd : l₁.Nodup)
    (φ : β → γ) (hmem : ∀ x ∈ l₁, φ x ∈ l₂)
    (hinj : ∀ x ∈ l₁, ∀ y ∈ l₁, φ x = φ y → x = y) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have hnotmem : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hfa : φ a ∈ l₂ := hmem a (by simp)
    have hle := ih (l₂.erase (φ a)) hnd_t
      (fun x hx => by
        have hne : φ x ≠ φ a := fun heq =>
          hnotmem (hinj x (List.mem_cons_of_mem a hx) a (by simp) heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hx)))
      (fun x hx y hy heq => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) heq)
    have hlen := List.length_erase_of_mem hfa
    have hpos : 0 < l₂.length := List.length_pos_of_mem hfa
    simp only [List.length_cons]
    omega

end ListHelpers

/-! ## Section 1: Finite Permutations, Cycle Decomposition & Lemma 1 -/

/-- A finite bijection on a duplicate-free domain `dom : List α`. -/
structure FinPerm (α : Type) [DecidableEq α] where
  dom : List α
  nodup : dom.Nodup
  f : α → α
  inv : α → α
  maps_to : ∀ x ∈ dom, f x ∈ dom
  inv_maps_to : ∀ x ∈ dom, inv x ∈ dom
  left_inv : ∀ x ∈ dom, inv (f x) = x
  right_inv : ∀ x ∈ dom, f (inv x) = x

namespace FinPerm

/-- Construct a `FinPerm` from a self-map `f` on a `Nodup` domain `dom` with a left inverse `inv`.
    Surjectivity, `inv_maps_to`, and `right_inv` follow automatically by finite pigeonhole! -/
def ofLeftInv {α : Type} [DecidableEq α] (dom : List α) (nodup : dom.Nodup)
    (f inv : α → α) (maps_to : ∀ x ∈ dom, f x ∈ dom)
    (left_inv : ∀ x ∈ dom, inv (f x) = x) : FinPerm α :=
  have hsurj : ∀ y ∈ dom, ∃ x ∈ dom, f x = y := by
    intro y hy
    have hnd_map : (dom.map f).Nodup := nodup_map_of_inj_on nodup fun a ha b hb h => by
      have h1 := left_inv a ha; have h2 := left_inv b hb; rw [← h1, ← h2, h]
    have hy_in : y ∈ dom.map f := Decidable.byContradiction fun hnot => by
      have hle := length_le_of_inj_map (y :: dom.map f) dom
        (List.nodup_cons.mpr ⟨hnot, hnd_map⟩) id
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hy
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz'
            exact maps_to a ha)
        (fun _ _ _ _ h => h)
      simp at hle; omega
    exact List.mem_map.mp hy_in
  { dom := dom
    nodup := nodup
    f := f
    inv := inv
    maps_to := maps_to
    inv_maps_to := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      rw [left_inv x hx]; exact hx
    left_inv := left_inv
    right_inv := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      rw [left_inv x hx] }

/-- `n`-fold iterate of `f`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (f x)

/-- `IsChain f xs` says consecutive elements of `xs` step by `f`. -/
def IsChain {α : Type} (f : α → α) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => f x = y ∧ IsChain f (y :: rest)

theorem isChain_append {α : Type} {f : α → α} {xs ys : List α}
    (hx : IsChain f xs) (hy : IsChain f ys)
    (hlink : ∀ (h1 : xs ≠ []) (h2 : ys ≠ []), f (xs.getLast h1) = ys.head h2) :
    IsChain f (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a t ih =>
    cases t with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b s =>
        exact ⟨hlink (by simp) (by simp), hy⟩
    | cons b s =>
      simp only [List.cons_append]
      refine ⟨hx.1, ih hx.2 ?_⟩
      intro _ h2
      have hlast : (a :: b :: s).getLast (by simp) = (b :: s).getLast (by simp) := rfl
      rw [← hlast]
      exact hlink (by simp) h2

theorem isChain_split {α : Type} {f : α → α} {xs ys : List α}
    (h : IsChain f (xs ++ ys)) :
    IsChain f xs ∧ IsChain f ys ∧
      ∀ (h1 : xs ≠ []) (h2 : ys ≠ []), f (xs.getLast h1) = ys.head h2 := by
  induction xs with
  | nil => exact ⟨trivial, h, fun h1 => absurd rfl h1⟩
  | cons a t ih =>
    cases t with
    | nil =>
      cases ys with
      | nil => exact ⟨trivial, trivial, fun _ h2 => absurd rfl h2⟩
      | cons b s =>
        exact ⟨trivial, h.2, fun _ _ => h.1⟩
    | cons b s =>
      simp only [List.cons_append] at h
      obtain ⟨h1, h2, h3⟩ := ih h.2
      refine ⟨⟨h.1, h1⟩, h2, fun _ hys => ?_⟩
      exact h3 (by simp) hys

theorem isChain_map_eq {α : Type} {f g : α → α} {xs : List α}
    (hc : IsChain f xs)
    (heq : ∀ x ∈ xs.dropLast, g x = f x) :
    IsChain g xs := by
  induction xs with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b s =>
      have ha : a ∈ (a :: b :: s).dropLast := by simp [List.dropLast]
      refine ⟨(heq a ha).trans hc.1, ih hc.2 ?_⟩
      intro x hx
      apply heq
      simp only [List.dropLast_cons_of_ne_nil (by simp : (b :: s) ≠ [])]
      exact List.mem_cons_of_mem a hx

section WithDecEq

variable {α : Type} [DecidableEq α]

theorem f_inj (π : FinPerm α) {x y : α} (hx : x ∈ π.dom) (hy : y ∈ π.dom)
    (h : π.f x = π.f y) : x = y := by
  have h1 := π.left_inv x hx
  have h2 := π.left_inv y hy
  rw [← h1, ← h2, h]

theorem iter_mem (π : FinPerm α) (n : Nat) {x : α} (hx : x ∈ π.dom) :
    iter π.f n x ∈ π.dom := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (π.maps_to x hx)

/-- `IsCycle π c` says `c` is a nonempty duplicate-free cyclic orbit of `π` in `π.dom`. -/
structure IsCycle (π : FinPerm α) (c : List α) : Prop where
  ne_nil : c ≠ []
  nodup : c.Nodup
  subset : ∀ x ∈ c, x ∈ π.dom
  chain : IsChain π.f c
  wrap : ∀ (h : c ≠ []), π.f (c.getLast h) = c.head h

/-- A cycle decomposition of `π` is a list of pairwise-disjoint cycles covering `π.dom`. -/
structure IsCycleDecomp (π : FinPerm α) (Cs : List (List α)) : Prop where
  all_cycles : ∀ c ∈ Cs, IsCycle π c
  cover : ∀ x, x ∈ π.dom ↔ ∃ c ∈ Cs, x ∈ c
  pairwise_disjoint : Cs.Pairwise (fun c₁ c₂ => ∀ x, x ∈ c₁ → x ∉ c₂)

theorem isCycle_f_mem {π : FinPerm α} {c : List α} (hc : IsCycle π c) {x : α} (hx : x ∈ c) :
    π.f x ∈ c := by
  have hchain := hc.chain
  have hwrap := hc.wrap hc.ne_nil
  obtain ⟨l₁, l₂, hEq⟩ := List.append_of_mem hx
  cases l₂ with
  | nil =>
    have hne' : l₁ ++ [x] ≠ [] := by simp
    have hlast : (l₁ ++ [x]).getLast hne' = x := getLast_append_singleton_aux l₁ x hne'
    have hwr : π.f ((l₁ ++ [x]).getLast hne') = (l₁ ++ [x]).head hne' := by
      subst hEq; exact hwrap
    rw [hlast] at hwr
    rw [hEq, hwr]
    exact List.head_mem hne'
  | cons y rest =>
    rw [hEq] at hchain ⊢
    have hsp := (isChain_split hchain).2.1
    rw [hsp.1]
    simp

theorem isCycle_iter_mem {π : FinPerm α} {c : List α} (hc : IsCycle π c)
    {x : α} (hx : x ∈ c) (n : Nat) :
    iter π.f n x ∈ c := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (isCycle_f_mem hc hx)

theorem isCycle_mem_of_iter {π : FinPerm α} {c : List α} (hc : IsCycle π c)
    {x y : α} (hx : x ∈ c) (hy : y ∈ c) :
    ∃ n, iter π.f n x = y := by
  have reach_from_head : ∀ (u : α) (t : List α), IsChain π.f (u :: t) →
      ∀ z ∈ u :: t, ∃ n, iter π.f n u = z := by
    intro u t
    induction t generalizing u with
    | nil =>
      intro _ z hz
      simp only [List.mem_singleton] at hz
      exact ⟨0, hz.symm⟩
    | cons b s ih =>
      intro hch z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨0, rfl⟩
      · obtain ⟨k, hk⟩ := ih b hch.2 z hz'
        exact ⟨k + 1, by simp only [iter, hch.1, hk]⟩
  have hwalk : ∀ (u : α) (rest : List α), IsChain π.f (u :: rest) →
      ∃ k, iter π.f k u = (u :: rest).getLast (by simp) := by
    intro u rest
    induction rest generalizing u with
    | nil => intro _; exact ⟨0, rfl⟩
    | cons v vs ih =>
      intro hcr
      obtain ⟨k, hk⟩ := ih v hcr.2
      exact ⟨k + 1, by simp only [iter, hcr.1, hk]; rfl⟩
  have reach_to_head : ∀ z ∈ c, ∃ n, iter π.f n z = c.head hc.ne_nil := by
    intro z hz
    obtain ⟨l₁, l₂, hEq⟩ := List.append_of_mem hz
    have hcr : IsChain π.f (z :: l₂) := by
      have hch := hc.chain
      rw [hEq] at hch
      exact (isChain_split hch).2.1
    obtain ⟨k, hk⟩ := hwalk z l₂ hcr
    refine ⟨k + 1, ?_⟩
    rw [iter_succ, hk]
    have hlast : (z :: l₂).getLast (by simp) = c.getLast hc.ne_nil := by
      subst hEq
      exact (List.getLast_append_of_ne_nil (l := l₁) (l' := z :: l₂) (by simp) (by simp)).symm
    rw [hlast, hc.wrap hc.ne_nil]
  obtain ⟨n₁, hn₁⟩ := reach_to_head x hx
  have hch_head : ∃ n₂, iter π.f n₂ (c.head hc.ne_nil) = y := by
    rcases c with _ | ⟨a, t⟩
    · exact absurd rfl hc.ne_nil
    · exact reach_from_head a t hc.chain y hy
  obtain ⟨n₂, hn₂⟩ := hch_head
  exact ⟨n₁ + n₂, by rw [iter_add, hn₁, hn₂]⟩

theorem isCycle_eq_set {π : FinPerm α} {c₁ c₂ : List α}
    (h₁ : IsCycle π c₁) (h₂ : IsCycle π c₂) {x : α} (hx₁ : x ∈ c₁) (hx₂ : x ∈ c₂) :
    ∀ y, y ∈ c₁ ↔ y ∈ c₂ := by
  intro y
  constructor
  · intro hy₁
    obtain ⟨n, rfl⟩ := isCycle_mem_of_iter h₁ hx₁ hy₁
    exact isCycle_iter_mem h₂ hx₂ n
  · intro hy₂
    obtain ⟨n, rfl⟩ := isCycle_mem_of_iter h₂ hx₂ hy₂
    exact isCycle_iter_mem h₁ hx₁ n

/-- Rotating a cycle to start at any of its elements produces another valid cycle with
    the exact same elements. -/
theorem isCycle_rotate_to {π : FinPerm α} {c : List α} (hc : IsCycle π c)
    {x : α} (hx : x ∈ c) :
    ∃ r : List α, IsCycle π (x :: r) ∧ (∀ y, y ∈ x :: r ↔ y ∈ c) ∧ (x :: r).length = c.length := by
  obtain ⟨l₁, l₂, hEq⟩ := List.append_of_mem hx
  have hsp := isChain_split (hEq ▸ hc.chain)
  have hnodup : (x :: (l₂ ++ l₁)).Nodup := by
    have hn := hEq ▸ hc.nodup
    rw [List.nodup_append] at hn
    have hn' : ((x :: l₂) ++ l₁).Nodup := by
      rw [List.nodup_append]
      exact ⟨hn.2.1, hn.1, fun a ha b hb => Ne.symm (hn.2.2 b hb a ha)⟩
    simpa using hn'
  have hmem_iff : ∀ y, y ∈ x :: (l₂ ++ l₁) ↔ y ∈ c := by
    intro y
    rw [hEq]
    simp only [List.mem_cons, List.mem_append]
    constructor
    · rintro (rfl | h2 | h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl h1
    · rintro (h1 | rfl | h2)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h2)
  refine ⟨l₂ ++ l₁, ⟨by simp, hnodup, fun y hy => hc.subset y ((hmem_iff y).mp hy), ?_, ?_⟩, hmem_iff, ?_⟩
  · have hch : IsChain π.f ((x :: l₂) ++ l₁) := by
      apply isChain_append hsp.2.1 hsp.1
      intro _ h1
      have hlast : (x :: l₂).getLast (by simp) = c.getLast hc.ne_nil := by
        subst hEq
        exact (List.getLast_append_of_ne_nil (l := l₁) (l' := x :: l₂) (by simp) (by simp)).symm
      have hhead : l₁.head h1 = c.head hc.ne_nil := by
        subst hEq
        exact (List.head_append_of_ne_nil h1).symm
      rw [hlast, hhead, hc.wrap hc.ne_nil]
    simpa using hch
  · intro _
    cases l₁ with
    | nil =>
      simp only [List.append_nil, List.head_cons]
      have hEq' : c = x :: l₂ := by simpa using hEq
      have hlast : (x :: l₂).getLast (by simp) = c.getLast hc.ne_nil := by subst hEq'; rfl
      have hhead : x = c.head hc.ne_nil := by subst hEq'; rfl
      rw [hlast, hhead, hc.wrap hc.ne_nil]
    | cons a s =>
      simp only [List.head_cons]
      have hlast : (x :: (l₂ ++ a :: s)).getLast (by simp) = (a :: s).getLast (by simp) :=
        List.getLast_append_of_ne_nil (l := x :: l₂) (l' := a :: s) (by simp) (by simp)
      rw [hlast]
      exact hsp.2.2 (by simp) (by simp)
  · rw [hEq]
    simp; omega

theorem isCycleDecomp_length_eq {π : FinPerm α} {Cs₁ Cs₂ : List (List α)}
    (h₁ : IsCycleDecomp π Cs₁) (h₂ : IsCycleDecomp π Cs₂) :
    Cs₁.length = Cs₂.length := by
  have hle : ∀ (A B : List (List α)), IsCycleDecomp π A → IsCycleDecomp π B →
      A.length ≤ B.length := by
    intro A B hA hB
    have hndA : A.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      exact hA.pairwise_disjoint.imp_of_mem fun {c₁ c₂} hc₁ _ hdisj heq => by
        subst heq
        have hne := (hA.all_cycles c₁ hc₁).ne_nil
        exact hdisj (c₁.head hne) (List.head_mem hne) (List.head_mem hne)
    let φ : List α → List α := fun c =>
      match c with
      | [] => []
      | x :: _ => (B.find? (fun c' => decide (x ∈ c'))).getD []
    apply length_le_of_inj_map A B hndA φ
    · intro c hc
      have hcyc := hA.all_cycles c hc
      cases hcEq : c with
      | nil => exact absurd hcEq hcyc.ne_nil
      | cons x rest =>
        have hxdom : x ∈ π.dom := hcyc.subset x (by rw [hcEq]; simp)
        obtain ⟨c', hc'B, hxc'⟩ := (hB.cover x).mp hxdom
        cases hf : B.find? (fun d' => decide (x ∈ d')) with
        | none =>
          have := List.find?_eq_none.mp hf c' hc'B
          simp [hxc'] at this
        | some d =>
          simp only [φ, hf, Option.getD_some]
          exact List.mem_of_find?_eq_some hf
    · intro c₁ hc₁ c₂ hc₂ heq
      have hcyc₁ := hA.all_cycles c₁ hc₁
      have hcyc₂ := hA.all_cycles c₂ hc₂
      cases h1 : c₁ with
      | nil => exact absurd h1 hcyc₁.ne_nil
      | cons x₁ r₁ =>
        cases h2 : c₂ with
        | nil => exact absurd h2 hcyc₂.ne_nil
        | cons x₂ r₂ =>
          have hx₁dom : x₁ ∈ π.dom := hcyc₁.subset x₁ (by rw [h1]; simp)
          have hx₂dom : x₂ ∈ π.dom := hcyc₂.subset x₂ (by rw [h2]; simp)
          obtain ⟨d₁, hd₁B, hx₁d₁⟩ := (hB.cover x₁).mp hx₁dom
          obtain ⟨d₂, hd₂B, hx₂d₂⟩ := (hB.cover x₂).mp hx₂dom
          cases hf₁ : B.find? (fun d' => decide (x₁ ∈ d')) with
          | none =>
            have := List.find?_eq_none.mp hf₁ d₁ hd₁B; simp [hx₁d₁] at this
          | some b₁ =>
            cases hf₂ : B.find? (fun d' => decide (x₂ ∈ d')) with
            | none =>
              have := List.find?_eq_none.mp hf₂ d₂ hd₂B; simp [hx₂d₂] at this
            | some b₂ =>
              simp only [φ, h1, h2, hf₁, hf₂, Option.getD_some] at heq
              subst heq
              have hb₁B : b₁ ∈ B := List.mem_of_find?_eq_some hf₁
              have hx₁b₁ : x₁ ∈ b₁ := of_decide_eq_true (List.find?_some (p := fun d' => decide (x₁ ∈ d')) hf₁)
              have hx₂b₁ : x₂ ∈ b₁ := of_decide_eq_true (List.find?_some (p := fun d' => decide (x₂ ∈ d')) hf₂)
              have hcycb := hB.all_cycles b₁ hb₁B
              have hx₁_in_c₂ : x₁ ∈ c₂ := by
                have hset := isCycle_eq_set hcycb hcyc₂ hx₂b₁ (by rw [h2]; simp)
                exact (hset x₁).mp hx₁b₁
              exact Decidable.byContradiction fun hne => by
                have hne' : c₁ ≠ c₂ := fun h => hne (by rw [← h1, ← h2, h])
                have hdisj := pairwise_ne_mem hA.pairwise_disjoint
                  (fun _ _ h z hz1 hz2 => h z hz2 hz1) hc₁ hc₂ hne'
                exact hdisj x₁ (by rw [h1]; simp) hx₁_in_c₂
  exact Nat.le_antisymm (hle Cs₁ Cs₂ h₁ h₂) (hle Cs₂ Cs₁ h₂ h₁)

/-! ### Computable Cycle Decomposition & `cycleCount` -/

/-- Trace the orbit of `start` under `f` with fuel `fuel`. -/
def traceOrbitAux (f : α → α) (start : α) : Nat → α → List α → List α
  | 0, _, acc => acc.reverse
  | fuel + 1, cur, acc =>
    let nxt := f cur
    if nxt = start then (cur :: acc).reverse
    else traceOrbitAux f start fuel nxt (cur :: acc)

/-- Computable orbit of `start` under `π`. -/
def traceOrbit (π : FinPerm α) (start : α) : List α :=
  traceOrbitAux π.f start π.dom.length start []

/-- Computably peel off cycles from `rem` with fuel. -/
def cycleDecompAux (π : FinPerm α) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, x :: rest =>
    let cyc := traceOrbit π x
    let rem' := (x :: rest).filter (fun y => decide (y ∉ cyc))
    cyc :: cycleDecompAux π fuel rem'

/-- Canonical computable cycle decomposition of `π`. -/
def cycleDecomp (π : FinPerm α) : List (List α) :=
  cycleDecompAux π π.dom.length π.dom

/-- Canonical computable cycle count `c(π)`. -/
def cycleCount (π : FinPerm α) : Nat :=
  (cycleDecomp π).length

/-- Every element in `π.dom` returns to itself within `≤ π.dom.length` steps. -/
theorem exists_return_le (π : FinPerm α) {x : α} (hx : x ∈ π.dom) :
    ∃ k, 1 ≤ k ∧ k ≤ π.dom.length ∧ iter π.f k x = x := by
  have hdup : ¬ ((List.range (π.dom.length + 1)).map (fun i => iter π.f i x)).Nodup := by
    intro hnd
    have hle := length_le_of_inj_map
      ((List.range (π.dom.length + 1)).map (fun i => iter π.f i x))
      π.dom hnd id
      (fun y hy => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        exact iter_mem π i hx)
      (fun _ _ _ _ h => h)
    simp at hle; omega
  have hex_nd : ∀ (l : List Nat), l.Nodup → ¬ (l.map (fun i => iter π.f i x)).Nodup →
      ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ iter π.f i x = iter π.f j x := by
    intro l hnd
    induction l with
    | nil => intro h; exact absurd List.nodup_nil h
    | cons a t ih =>
      intro h
      have ⟨hant, hndt⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.nodup_cons] at h
      by_cases ha : iter π.f a x ∈ t.map (fun i => iter π.f i x)
      · obtain ⟨b, hb, hEq⟩ := List.mem_map.mp ha
        have hab : a ≠ b := fun heq => hant (heq ▸ hb)
        exact ⟨a, by simp, b, List.mem_cons_of_mem a hb, hab, hEq.symm⟩
      · have hnt : ¬ (t.map (fun i => iter π.f i x)).Nodup := fun ht => h ⟨ha, ht⟩
        obtain ⟨i, hi, j, hj, hij, hEq⟩ := ih hndt hnt
        exact ⟨i, List.mem_cons_of_mem a hi, j, List.mem_cons_of_mem a hj, hij, hEq⟩
  obtain ⟨i, hi, j, hj, hij, hEq⟩ := hex_nd (List.range (π.dom.length + 1)) List.nodup_range hdup
  rw [List.mem_range] at hi hj
  have cancel : ∀ m {u v : α}, u ∈ π.dom → v ∈ π.dom →
      iter π.f m u = iter π.f m v → u = v := by
    intro m
    induction m with
    | zero => intro _ _ _ _ h; exact h
    | succ m ih =>
      intro u v hu hv h
      rw [iter_succ, iter_succ] at h
      exact ih hu hv (π.f_inj (iter_mem π m hu) (iter_mem π m hv) h)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, by omega, ?_⟩
    have hsplit : j = i + (j - i) := by omega
    rw [hsplit, iter_add] at hEq
    have hcomm : iter π.f (j - i) (iter π.f i x) = iter π.f i (iter π.f (j - i) x) := by
      rw [← iter_add, Nat.add_comm, iter_add]
    rw [hcomm] at hEq
    exact (cancel i hx (iter_mem π (j - i) hx) hEq).symm
  · refine ⟨i - j, by omega, by omega, ?_⟩
    have hsplit : i = j + (i - j) := by omega
    rw [hsplit, iter_add] at hEq
    have hcomm : iter π.f (i - j) (iter π.f j x) = iter π.f j (iter π.f (i - j) x) := by
      rw [← iter_add, Nat.add_comm, iter_add]
    rw [hcomm] at hEq
    exact cancel j (iter_mem π (i - j) hx) hx hEq

/-- Existence of a minimal return period `p` (`1 ≤ p ≤ π.dom.length`). -/
theorem exists_min_period (π : FinPerm α) {x : α} (hx : x ∈ π.dom) :
    ∃ p, 1 ≤ p ∧ p ≤ π.dom.length ∧ iter π.f p x = x ∧
      ∀ k, 1 ≤ k → k < p → iter π.f k x ≠ x := by
  obtain ⟨m, hm1, hmle, hmeq⟩ := exists_return_le π hx
  have hmin : ∀ n, (∃ k, 1 ≤ k ∧ k ≤ n ∧ iter π.f k x = x) →
      ∃ p, 1 ≤ p ∧ p ≤ n ∧ iter π.f p x = x ∧ ∀ k, 1 ≤ k → k < p → iter π.f k x ≠ x := by
    intro n
    induction n with
    | zero => intro ⟨k, hk1, hk0, _⟩; omega
    | succ n ih =>
      intro hex
      by_cases hprev : ∃ k, 1 ≤ k ∧ k ≤ n ∧ iter π.f k x = x
      · obtain ⟨p, hp1, hple, hpeq, hpmin⟩ := ih hprev
        exact ⟨p, hp1, Nat.le_succ_of_le hple, hpeq, hpmin⟩
      · obtain ⟨k, hk1, hkle, hkeq⟩ := hex
        have hk : k = n + 1 := Decidable.byContradiction fun hne =>
          hprev ⟨k, hk1, by omega, hkeq⟩
        subst hk
        refine ⟨n + 1, hk1, Nat.le_refl _, hkeq, ?_⟩
        intro j hj1 hjlt hjeq
        exact hprev ⟨j, hj1, by omega, hjeq⟩
  exact hmin π.dom.length ⟨m, hm1, hmle, hmeq⟩

private theorem traceOrbitAux_eq (π : FinPerm α) (x : α) (p : Nat)
    (hpeq : iter π.f p x = x)
    (hpmin : ∀ k, 1 ≤ k → k < p → iter π.f k x ≠ x) :
    ∀ (r : Nat) (fuel : Nat) (acc : List α),
      r < p → p - r ≤ fuel →
      traceOrbitAux π.f x fuel (iter π.f r x) acc =
        acc.reverse ++ ((List.range (p - r)).map (fun i => iter π.f (r + i) x)) := by
  intro r fuel
  induction fuel generalizing r with
  | zero => intro _ _ hle; omega
  | succ fuel ih =>
    intro acc hr hle
    simp only [traceOrbitAux]
    have hnext : π.f (iter π.f r x) = iter π.f (r + 1) x := (iter_succ π.f r x).symm
    rw [hnext]
    by_cases hlast : r + 1 = p
    · have hcond : iter π.f (r + 1) x = x := hlast ▸ hpeq
      simp only [hcond, ↓reduceIte]
      have hsub : p - r = 1 := by omega
      rw [hsub]
      simp [List.range_succ]
    · have hlt : r + 1 < p := by omega
      have hcond : iter π.f (r + 1) x ≠ x := hpmin (r + 1) (by omega) hlt
      simp only [hcond, ↓reduceIte]
      rw [ih (r + 1) (iter π.f r x :: acc) hlt (by omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hsub : p - r = (p - (r + 1)) + 1 := by omega
      rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1; omega

theorem traceOrbit_isCycle (π : FinPerm α) {x : α} (hx : x ∈ π.dom) :
    IsCycle π (traceOrbit π x) ∧ x ∈ traceOrbit π x := by
  obtain ⟨p, hp1, hple, hpeq, hpmin⟩ := exists_min_period π hx
  have htr : traceOrbit π x = (List.range p).map (fun i => iter π.f i x) := by
    unfold traceOrbit
    have h := traceOrbitAux_eq π x p hpeq hpmin 0 π.dom.length [] (by omega) (by omega)
    simpa [iter] using h
  rw [htr]
  have hne : ((List.range p).map (fun i => iter π.f i x)) ≠ [] := by
    simp; omega
  have hnd : ((List.range p).map (fun i => iter π.f i x)).Nodup := by
    apply nodup_map_of_inj_on List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    exact Decidable.byContradiction fun hne_ij => by
      have cancel : ∀ m {u v : α}, u ∈ π.dom → v ∈ π.dom →
          iter π.f m u = iter π.f m v → u = v := by
        intro m
        induction m with
        | zero => intro _ _ _ _ h; exact h
        | succ m ih =>
          intro u v hu hv h
          rw [iter_succ, iter_succ] at h
          exact ih hu hv (π.f_inj (iter_mem π m hu) (iter_mem π m hv) h)
      rcases Nat.lt_or_gt_of_ne hne_ij with hlt | hgt
      · have hsplit : j = i + (j - i) := by omega
        rw [hsplit, iter_add] at hij
        have hcomm : iter π.f (j - i) (iter π.f i x) = iter π.f i (iter π.f (j - i) x) := by
          rw [← iter_add, Nat.add_comm, iter_add]
        rw [hcomm] at hij
        exact hpmin (j - i) (by omega) (by omega) (cancel i hx (iter_mem π (j - i) hx) hij).symm
      · have hsplit : i = j + (i - j) := by omega
        rw [hsplit, iter_add] at hij
        have hcomm : iter π.f (i - j) (iter π.f j x) = iter π.f j (iter π.f (i - j) x) := by
          rw [← iter_add, Nat.add_comm, iter_add]
        rw [hcomm] at hij
        exact hpmin (i - j) (by omega) (by omega) (cancel j (iter_mem π (i - j) hx) hx hij)
  have hsub : ∀ y ∈ (List.range p).map (fun i => iter π.f i x), y ∈ π.dom := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact iter_mem π i hx
  have hchain : IsChain π.f ((List.range p).map (fun i => iter π.f i x)) := by
    have hgen : ∀ (n s : Nat), IsChain π.f ((List.range n).map (fun i => iter π.f (s + i) x)) := by
      intro n
      induction n with
      | zero => intro _; trivial
      | succ n ih =>
        intro s
        cases n with
        | zero => trivial
        | succ n =>
          have hstep : ((List.range (n + 1)).map (fun i => iter π.f (s + (i + 1)) x)) =
              ((List.range (n + 1)).map (fun i => iter π.f ((s + 1) + i) x)) := by
            apply List.map_congr_left; intro i _; congr 1; omega
          have hgen_s : ((List.range (n + 2)).map (fun i => iter π.f (s + i) x)) =
              iter π.f s x :: ((List.range (n + 1)).map (fun i => iter π.f ((s + 1) + i) x)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.add_zero]
            congr 1
          rw [hgen_s]
          have htail := ih (s + 1)
          have htail_eq : ((List.range (n + 1)).map (fun i => iter π.f ((s + 1) + i) x)) =
              iter π.f (s + 1) x :: ((List.range n).map (fun i => iter π.f ((s + 1) + (i + 1)) x)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            rfl
          rw [htail_eq] at htail ⊢
          exact ⟨(iter_succ π.f s x).symm, htail⟩
    simpa using hgen p 0
  have hwrap : ∀ (h : ((List.range p).map (fun i => iter π.f i x)) ≠ []),
      π.f (((List.range p).map (fun i => iter π.f i x)).getLast h) =
        ((List.range p).map (fun i => iter π.f i x)).head h := by
    intro _
    have hp_eq : p = (p - 1) + 1 := by omega
    have hlast : ((List.range p).map (fun i => iter π.f i x)).getLast hne = iter π.f (p - 1) x := by
      have haux_last : ∀ m (hm : ((List.range (m + 1)).map (fun i => iter π.f i x)) ≠ []),
          ((List.range (m + 1)).map (fun i => iter π.f i x)).getLast hm = iter π.f m x := by
        intro m hm
        have h1 : (List.range (m + 1)).map (fun i => iter π.f i x) =
            (List.range m).map (fun i => iter π.f i x) ++ [iter π.f m x] := by
          rw [List.range_succ, List.map_append, List.map_singleton]
        have h2 := getLast_append_singleton_aux ((List.range m).map (fun i => iter π.f i x))
          (iter π.f m x) (by simp)
        simp [h1]
      have := haux_last (p - 1) (by rw [← hp_eq]; exact hne)
      have hmap : (List.range p).map (fun i => iter π.f i x) =
          (List.range (p - 1 + 1)).map (fun i => iter π.f i x) := congrArg (List.map _) (congrArg List.range hp_eq)
      exact Eq.trans (by congr 1) this
    have hhead : ((List.range p).map (fun i => iter π.f i x)).head hne = x := by
      have haux_head : ∀ m (hm : ((List.range (m + 1)).map (fun i => iter π.f i x)) ≠ []),
          ((List.range (m + 1)).map (fun i => iter π.f i x)).head hm = x := by
        intro m hm
        have h1 : (List.range (m + 1)).map (fun i => iter π.f i x) =
            x :: ((List.range m).map (fun i => iter π.f (i + 1) x)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        simp [h1]
      have := haux_head (p - 1) (by rw [← hp_eq]; exact hne)
      simpa [← hp_eq] using this
    rw [hlast, hhead, ← iter_succ π.f (p - 1) x]
    have : p - 1 + 1 = p := by omega
    rw [this, hpeq]
  refine ⟨⟨hne, hnd, hsub, hchain, hwrap⟩, ?_⟩
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

theorem cycleDecomp_isCycleDecomp (π : FinPerm α) : IsCycleDecomp π (cycleDecomp π) := by
  have haux : ∀ (fuel : Nat) (rem : List α),
      rem.length ≤ fuel →
      (∀ x ∈ rem, x ∈ π.dom) →
      (∀ x ∈ rem, π.f x ∈ rem) →
      (∀ c ∈ cycleDecompAux π fuel rem, IsCycle π c) ∧
      (∀ x, x ∈ rem ↔ ∃ c ∈ cycleDecompAux π fuel rem, x ∈ c) ∧
      (cycleDecompAux π fuel rem).Pairwise (fun c₁ c₂ => ∀ x, x ∈ c₁ → x ∉ c₂) := by
    intro fuel
    induction fuel with
    | zero =>
      intro rem hlen _ _
      cases rem with
      | nil => exact ⟨fun _ h => by simp [cycleDecompAux] at h, fun _ => by simp [cycleDecompAux], List.Pairwise.nil⟩
      | cons _ _ => simp at hlen
    | succ fuel ih =>
      intro rem hlen hsub hclosed
      cases rem with
      | nil => exact ⟨fun _ h => by simp [cycleDecompAux] at h, fun _ => by simp [cycleDecompAux], List.Pairwise.nil⟩
      | cons x rest =>
        simp only [cycleDecompAux]
        have hxdom : x ∈ π.dom := hsub x (by simp)
        obtain ⟨hcyc, hxcyc⟩ := traceOrbit_isCycle π hxdom
        let rem' := (x :: rest).filter (fun y => decide (y ∉ traceOrbit π x))
        have hrem'_len : rem'.length ≤ fuel := by
          have hlt : rem'.length < (x :: rest).length := by
            have hdec : decide (x ∉ traceOrbit π x) = false := decide_eq_false (fun h => h hxcyc)
            have hfilt : rem' = rest.filter (fun y => decide (y ∉ traceOrbit π x)) := by
              simp [rem', hdec]
            rw [hfilt]
            have hle := List.length_filter_le (fun y => decide (y ∉ traceOrbit π x)) rest
            simp only [List.length_cons]
            omega
          simp only [List.length_cons] at hlen hlt
          omega
        have hrem'_sub : ∀ y ∈ rem', y ∈ π.dom := fun y hy =>
          hsub y (List.mem_filter.mp hy).1
        have hrem'_closed : ∀ y ∈ rem', π.f y ∈ rem' := by
          intro y hy
          obtain ⟨hy_rem, hy_not⟩ := List.mem_filter.mp hy
          have hynot : y ∉ traceOrbit π x := of_decide_eq_true hy_not
          refine List.mem_filter.mpr ⟨hclosed y hy_rem, decide_eq_true ?_⟩
          intro hfy_in
          have hcyc_y := (traceOrbit_isCycle π (hsub y hy_rem)).1
          have hy_in_y := (traceOrbit_isCycle π (hsub y hy_rem)).2
          have hfy_in_y := isCycle_f_mem hcyc_y hy_in_y
          have hset := isCycle_eq_set hcyc_y hcyc hfy_in_y hfy_in
          exact hynot ((hset y).mp hy_in_y)
        have hcyc_in_rem : ∀ y ∈ traceOrbit π x, y ∈ x :: rest := by
          intro y hy
          obtain ⟨k, rfl⟩ := isCycle_mem_of_iter hcyc hxcyc hy
          have hiter_rem : ∀ n (z : α), z ∈ x :: rest → iter π.f n z ∈ x :: rest := by
            intro n
            induction n with
            | zero => intro _ hz; exact hz
            | succ n ihn => intro z hz; exact ihn (π.f z) (hclosed z hz)
          exact hiter_rem k x (by simp)
        obtain ⟨ih_cyc, ih_cov, ih_disj⟩ := ih rem' hrem'_len hrem'_sub hrem'_closed
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hcyc
          · exact ih_cyc c hc'
        · intro y
          constructor
          · intro hy
            by_cases hyc : y ∈ traceOrbit π x
            · exact ⟨traceOrbit π x, by simp, hyc⟩
            · have hy' : y ∈ rem' := List.mem_filter.mpr ⟨hy, decide_eq_true hyc⟩
              obtain ⟨c, hc, hyc'⟩ := (ih_cov y).mp hy'
              exact ⟨c, List.mem_cons_of_mem _ hc, hyc'⟩
          · rintro ⟨c, hc, hyc⟩
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc'
            · exact hcyc_in_rem y hyc
            · exact (List.mem_filter.mp ((ih_cov y).mpr ⟨c, hc', hyc⟩)).1
        · rw [List.pairwise_cons]
          refine ⟨?_, ih_disj⟩
          intro c hc z hzc hzc'
          have hzrem' : z ∈ rem' := (ih_cov z).mpr ⟨c, hc, hzc'⟩
          exact (of_decide_eq_true (List.mem_filter.mp hzrem').2) hzc
  obtain ⟨h1, h2, h3⟩ := haux π.dom.length π.dom (Nat.le_refl _) (fun _ h => h) π.maps_to
  exact ⟨h1, h2, h3⟩

theorem cycleCount_eq_of_isCycleDecomp {π : FinPerm α} {Cs : List (List α)}
    (h : IsCycleDecomp π Cs) : Cs.length = cycleCount π :=
  isCycleDecomp_length_eq h (cycleDecomp_isCycleDecomp π)

/-! ### Lemma 1: Single-Pane Gluing–Transposition Principle -/

/-- The glued permutation `gluePerm π b₁ b₂` obtained by contracting `(b₁ b₂) ∘ π`
    onto `π.dom \ {b₁, b₂}`. -/
def gluePerm (π : FinPerm α) (b₁ b₂ : α)
    (hb₁ : b₁ ∈ π.dom) (hb₂ : b₂ ∈ π.dom) (hne : b₁ ≠ b₂)
    (hno12 : π.f b₁ ≠ b₂) (hno21 : π.f b₂ ≠ b₁)
    (hno11 : π.f b₁ ≠ b₁) (hno22 : π.f b₂ ≠ b₂) : FinPerm α where
  dom := π.dom.filter (fun z => decide (z ≠ b₁ ∧ z ≠ b₂))
  nodup := π.nodup.filter _
  f := fun x =>
    let y := π.f x
    if y = b₁ then π.f b₂ else if y = b₂ then π.f b₁ else y
  inv := fun x =>
    let y := π.inv x
    if y = b₁ then π.inv b₂ else if y = b₂ then π.inv b₁ else y
  maps_to := by
    intro x hx
    have hxdom : x ∈ π.dom := (List.mem_filter.mp hx).1
    have hmem_filt : ∀ z ∈ π.dom, z ≠ b₁ → z ≠ b₂ →
        z ∈ π.dom.filter (fun z => decide (z ≠ b₁ ∧ z ≠ b₂)) := fun z hz h1 h2 =>
      List.mem_filter.mpr ⟨hz, decide_eq_true ⟨h1, h2⟩⟩
    dsimp only
    split
    · exact hmem_filt (π.f b₂) (π.maps_to b₂ hb₂) hno21 hno22
    · split
      · exact hmem_filt (π.f b₁) (π.maps_to b₁ hb₁) hno11 hno12
      · rename_i h1 h2
        exact hmem_filt (π.f x) (π.maps_to x hxdom) h1 h2
  inv_maps_to := by
    intro x hx
    have hxdom : x ∈ π.dom := (List.mem_filter.mp hx).1
    have hmem_filt : ∀ z ∈ π.dom, z ≠ b₁ → z ≠ b₂ →
        z ∈ π.dom.filter (fun z => decide (z ≠ b₁ ∧ z ≠ b₂)) := fun z hz h1 h2 =>
      List.mem_filter.mpr ⟨hz, decide_eq_true ⟨h1, h2⟩⟩
    have hinv11 : π.inv b₁ ≠ b₁ := fun h => hno11 (by have hr := π.right_inv b₁ hb₁; rw [h] at hr; exact hr)
    have hinv22 : π.inv b₂ ≠ b₂ := fun h => hno22 (by have hr := π.right_inv b₂ hb₂; rw [h] at hr; exact hr)
    have hinv12 : π.inv b₁ ≠ b₂ := fun h => hno21 (by rw [← h, π.right_inv b₁ hb₁])
    have hinv21 : π.inv b₂ ≠ b₁ := fun h => hno12 (by rw [← h, π.right_inv b₂ hb₂])
    dsimp only
    split
    · exact hmem_filt (π.inv b₂) (π.inv_maps_to b₂ hb₂) hinv21 hinv22
    · split
      · exact hmem_filt (π.inv b₁) (π.inv_maps_to b₁ hb₁) hinv11 hinv12
      · rename_i h1 h2
        exact hmem_filt (π.inv x) (π.inv_maps_to x hxdom) h1 h2
  left_inv := by
    intro x hx
    obtain ⟨hxdom, hne12⟩ := List.mem_filter.mp hx
    obtain ⟨hxne1, hxne2⟩ := of_decide_eq_true hne12
    dsimp only
    split
    · rename_i h1
      rw [π.left_inv b₂ hb₂]
      simp only [hne.symm, ↓reduceIte]
      have : π.inv (π.f x) = x := π.left_inv x hxdom
      rw [h1] at this; exact this
    · split
      · rename_i h1 h2
        rw [π.left_inv b₁ hb₁]
        simp only [↓reduceIte]
        have : π.inv (π.f x) = x := π.left_inv x hxdom
        rw [h2] at this; exact this
      · rw [π.left_inv x hxdom]
        simp [hxne1, hxne2]
  right_inv := by
    intro x hx
    obtain ⟨hxdom, hne12⟩ := List.mem_filter.mp hx
    obtain ⟨hxne1, hxne2⟩ := of_decide_eq_true hne12
    dsimp only
    split
    · rename_i h1
      rw [π.right_inv b₂ hb₂]
      simp only [hne.symm, ↓reduceIte]
      have : π.f (π.inv x) = x := π.right_inv x hxdom
      rw [h1] at this; exact this
    · split
      · rename_i h1 h2
        rw [π.right_inv b₁ hb₁]
        simp only [↓reduceIte]
        have : π.f (π.inv x) = x := π.right_inv x hxdom
        rw [h2] at this; exact this
      · rw [π.right_inv x hxdom]
        simp [hxne1, hxne2]

/-- Two elements `b₁, b₂` are in the same cycle of `π` iff `b₂` is reachable from `b₁`. -/
def SameCycle (π : FinPerm α) (b₁ b₂ : α) : Prop :=
  ∃ n, iter π.f n b₁ = b₂

private theorem isCycle_glue_disjoint {π : FinPerm α} {b₁ b₂ : α}
    (hb₁ : b₁ ∈ π.dom) (hb₂ : b₂ ∈ π.dom) (hne : b₁ ≠ b₂)
    (hno12 : π.f b₁ ≠ b₂) (hno21 : π.f b₂ ≠ b₁)
    (hno11 : π.f b₁ ≠ b₁) (hno22 : π.f b₂ ≠ b₂)
    {c : List α} (hc : IsCycle π c) (h1 : b₁ ∉ c) (h2 : b₂ ∉ c) :
    IsCycle (gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22) c := by
  let g := gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22
  have hfeq : ∀ x ∈ c, g.f x = π.f x := by
    intro x hx
    have hfx : π.f x ∈ c := isCycle_f_mem hc hx
    have hne1 : π.f x ≠ b₁ := fun h => h1 (h ▸ hfx)
    have hne2 : π.f x ≠ b₂ := fun h => h2 (h ▸ hfx)
    simp [g, gluePerm, hne1, hne2]
  refine ⟨hc.ne_nil, hc.nodup, ?_, ?_, ?_⟩
  · intro x hx
    have hxne1 : x ≠ b₁ := fun h => h1 (h ▸ hx)
    have hxne2 : x ≠ b₂ := fun h => h2 (h ▸ hx)
    exact List.mem_filter.mpr ⟨hc.subset x hx, decide_eq_true ⟨hxne1, hxne2⟩⟩
  · exact isChain_map_eq hc.chain (fun x hx => hfeq x (mem_of_mem_dropLast_aux hx))
  · intro hne'
    rw [hfeq _ (List.getLast_mem hne')]
    exact hc.wrap hne'

/-- **Lemma 1 (Merging Case):** If `b₁, b₂` lie in distinct cycles of `π`, then
    `cycleCount (gluePerm π b₁ b₂) + 1 = cycleCount π`. -/
theorem cycleCount_glue_diff (π : FinPerm α) (b₁ b₂ : α)
    (hb₁ : b₁ ∈ π.dom) (hb₂ : b₂ ∈ π.dom) (hne : b₁ ≠ b₂)
    (hno12 : π.f b₁ ≠ b₂) (hno21 : π.f b₂ ≠ b₁)
    (hno11 : π.f b₁ ≠ b₁) (hno22 : π.f b₂ ≠ b₂)
    (hdiff : ¬ SameCycle π b₁ b₂) :
    cycleCount (gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22) + 1 = cycleCount π := by
  let g := gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22
  let Cs := cycleDecomp π
  have hCs := cycleDecomp_isCycleDecomp π
  obtain ⟨c₁, hc₁Cs, hb₁c₁⟩ := (hCs.cover b₁).mp hb₁
  obtain ⟨c₂, hc₂Cs, hb₂c₂⟩ := (hCs.cover b₂).mp hb₂
  have hcyc₁ := hCs.all_cycles c₁ hc₁Cs
  have hcyc₂ := hCs.all_cycles c₂ hc₂Cs
  have hc₁ne₂ : c₁ ≠ c₂ := by
    intro heq; subst heq
    exact hdiff (isCycle_mem_of_iter hcyc₁ hb₁c₁ hb₂c₂)
  have hdisj12 : ∀ x, x ∈ c₁ → x ∉ c₂ :=
    pairwise_ne_mem hCs.pairwise_disjoint (fun _ _ h z hz1 hz2 => h z hz2 hz1) hc₁Cs hc₂Cs hc₁ne₂
  obtain ⟨r₁, hr₁cyc, hr₁set, _⟩ := isCycle_rotate_to hcyc₁ hb₁c₁
  obtain ⟨r₂, hr₂cyc, hr₂set, _⟩ := isCycle_rotate_to hcyc₂ hb₂c₂
  have hr₁ne : r₁ ≠ [] := by
    intro h; subst h; exact hno11 (hr₁cyc.wrap (by simp))
  have hr₂ne : r₂ ≠ [] := by
    intro h; subst h; exact hno22 (hr₂cyc.wrap (by simp))
  have hb₁_not_r₁ : b₁ ∉ r₁ := (List.nodup_cons.mp hr₁cyc.nodup).1
  have hb₂_not_r₂ : b₂ ∉ r₂ := (List.nodup_cons.mp hr₂cyc.nodup).1
  have hr₁_disj_r₂ : ∀ x, x ∈ r₁ → x ∉ r₂ := fun x hx1 hx2 =>
    hdisj12 x ((hr₁set x).mp (List.mem_cons_of_mem b₁ hx1))
      ((hr₂set x).mp (List.mem_cons_of_mem b₂ hx2))
  have hb₁_not_r₂ : b₁ ∉ r₂ := fun h =>
    hdisj12 b₁ hb₁c₁ ((hr₂set b₁).mp (List.mem_cons_of_mem b₂ h))
  have hb₂_not_r₁ : b₂ ∉ r₁ := fun h =>
    hdisj12 b₂ ((hr₁set b₂).mp (List.mem_cons_of_mem b₁ h)) hb₂c₂
  have hstep_dropLast : ∀ (l : List α), IsChain π.f l → ∀ u ∈ l.dropLast, π.f u ∈ l := by
    intro l
    induction l with
    | nil => intro _ _ hu; simp at hu
    | cons a t ih =>
      intro hcl u hu
      cases t with
      | nil => simp [List.dropLast] at hu
      | cons b s =>
        simp only [List.dropLast_cons_of_ne_nil (by simp : b :: s ≠ []), List.mem_cons] at hu
        rcases hu with rfl | hu'
        · rw [hcl.1]; simp
        · exact List.mem_cons_of_mem a (ih hcl.2 u hu')
  have hmerged : IsCycle g (r₁ ++ r₂) := by
    have h1_hd : π.f b₁ = r₁.head hr₁ne := by
      cases r₁ with
      | nil => exact absurd rfl hr₁ne
      | cons a s => exact hr₁cyc.chain.1
    have h2_hd : π.f b₂ = r₂.head hr₂ne := by
      cases r₂ with
      | nil => exact absurd rfl hr₂ne
      | cons a s => exact hr₂cyc.chain.1
    have h1_last : π.f (r₁.getLast hr₁ne) = b₁ := by
      have h := hr₁cyc.wrap (by simp)
      have hgl : (b₁ :: r₁).getLast (by simp) = r₁.getLast hr₁ne := by
        cases r₁ with
        | nil => exact absurd rfl hr₁ne
        | cons a s => rfl
      rw [hgl] at h; exact h
    have h2_last : π.f (r₂.getLast hr₂ne) = b₂ := by
      have h := hr₂cyc.wrap (by simp)
      have hgl : (b₂ :: r₂).getLast (by simp) = r₂.getLast hr₂ne := by
        cases r₂ with
        | nil => exact absurd rfl hr₂ne
        | cons a s => rfl
      rw [hgl] at h; exact h
    have hchain_r₁ : IsChain g.f r₁ := by
      have hch1 : IsChain π.f r₁ := by
        cases r₁ with
        | nil => trivial
        | cons a s => exact hr₁cyc.chain.2
      apply isChain_map_eq hch1
      intro x hx
      have hfx := hstep_dropLast r₁ hch1 x hx
      have hne1 : π.f x ≠ b₁ := fun h => hb₁_not_r₁ (h ▸ hfx)
      have hne2 : π.f x ≠ b₂ := fun h => hb₂_not_r₁ (h ▸ hfx)
      simp [g, gluePerm, hne1, hne2]
    have hchain_r₂ : IsChain g.f r₂ := by
      have hch2 : IsChain π.f r₂ := by
        cases r₂ with
        | nil => trivial
        | cons a s => exact hr₂cyc.chain.2
      apply isChain_map_eq hch2
      intro x hx
      have hfx := hstep_dropLast r₂ hch2 x hx
      have hne1 : π.f x ≠ b₁ := fun h => hb₁_not_r₂ (h ▸ hfx)
      have hne2 : π.f x ≠ b₂ := fun h => hb₂_not_r₂ (h ▸ hfx)
      simp [g, gluePerm, hne1, hne2]
    refine ⟨by simp [hr₁ne], ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨(List.nodup_cons.mp hr₁cyc.nodup).2, (List.nodup_cons.mp hr₂cyc.nodup).2,
        fun a ha b hb heq => hr₁_disj_r₂ a ha (heq ▸ hb)⟩
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · have hne1 : x ≠ b₁ := fun h => hb₁_not_r₁ (h ▸ hx1)
        have hne2 : x ≠ b₂ := fun h => hb₂_not_r₁ (h ▸ hx1)
        exact List.mem_filter.mpr ⟨hr₁cyc.subset x (List.mem_cons_of_mem b₁ hx1), decide_eq_true ⟨hne1, hne2⟩⟩
      · have hne1 : x ≠ b₁ := fun h => hb₁_not_r₂ (h ▸ hx2)
        have hne2 : x ≠ b₂ := fun h => hb₂_not_r₂ (h ▸ hx2)
        exact List.mem_filter.mpr ⟨hr₂cyc.subset x (List.mem_cons_of_mem b₂ hx2), decide_eq_true ⟨hne1, hne2⟩⟩
    · apply isChain_append hchain_r₁ hchain_r₂
      intro _ _
      simp only [g, gluePerm, h1_last, ↓reduceIte, h2_hd]
    · intro _
      rw [List.getLast_append_of_ne_nil (l := r₁) (l' := r₂) (by simp [hr₁ne]) hr₂ne,
          List.head_append_of_ne_nil hr₁ne]
      simp only [g, gluePerm, h2_last, hne.symm, ↓reduceIte, h1_hd]
  let restCs := (Cs.erase c₁).erase c₂
  let Cs' := (r₁ ++ r₂) :: restCs
  have hCs_nd : Cs.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hCs.pairwise_disjoint.imp_of_mem fun {u v} hu _ hd heq => by
      subst heq
      have hne' := (hCs.all_cycles u hu).ne_nil
      exact hd (u.head hne') (List.head_mem hne') (List.head_mem hne')
  have hrest_sub : ∀ c ∈ restCs, c ∈ Cs ∧ c ≠ c₁ ∧ c ≠ c₂ := by
    intro c hc
    have hc' : c ∈ (Cs.erase c₁).erase c₂ := hc
    have hc1 : c ∈ Cs.erase c₁ := List.mem_of_mem_erase hc'
    have hne2 : c ≠ c₂ := fun h => not_mem_erase_of_nodup (hCs_nd.erase c₁) (h ▸ hc')
    have hne1 : c ≠ c₁ := fun h => not_mem_erase_of_nodup hCs_nd (h ▸ hc1)
    exact ⟨List.mem_of_mem_erase hc1, hne1, hne2⟩
  have hrest_disj : ∀ c ∈ restCs, (∀ x, x ∈ c → x ∉ c₁) ∧ (∀ x, x ∈ c → x ∉ c₂) := by
    intro c hc
    obtain ⟨hcCs, hne1, hne2⟩ := hrest_sub c hc
    exact ⟨pairwise_ne_mem hCs.pairwise_disjoint (fun _ _ h z hz1 hz2 => h z hz2 hz1) hcCs hc₁Cs hne1,
           pairwise_ne_mem hCs.pairwise_disjoint (fun _ _ h z hz1 hz2 => h z hz2 hz1) hcCs hc₂Cs hne2⟩
  have hCs'_decomp : IsCycleDecomp g Cs' := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [Cs', List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hmerged
      · obtain ⟨hcCs, _, _⟩ := hrest_sub c hc'
        obtain ⟨hd1, hd2⟩ := hrest_disj c hc'
        exact isCycle_glue_disjoint hb₁ hb₂ hne hno12 hno21 hno11 hno22
          (hCs.all_cycles c hcCs) (fun h => hd1 b₁ h hb₁c₁) (fun h => hd2 b₂ h hb₂c₂)
    · intro x
      constructor
      · intro hx
        obtain ⟨hxdom, hne12⟩ := List.mem_filter.mp hx
        obtain ⟨hxne1, hxne2⟩ := of_decide_eq_true hne12
        obtain ⟨c, hcCs, hxc⟩ := (hCs.cover x).mp hxdom
        by_cases h1 : c = c₁
        · subst h1
          have hxr : x ∈ b₁ :: r₁ := (hr₁set x).mpr hxc
          simp only [List.mem_cons, hxne1, false_or] at hxr
          exact ⟨r₁ ++ r₂, by simp [Cs'], List.mem_append_left r₂ hxr⟩
        · by_cases h2 : c = c₂
          · subst h2
            have hxr : x ∈ b₂ :: r₂ := (hr₂set x).mpr hxc
            simp only [List.mem_cons, hxne2, false_or] at hxr
            exact ⟨r₁ ++ r₂, by simp [Cs'], List.mem_append_right r₁ hxr⟩
          · have hcrem : c ∈ restCs :=
              (List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr hcCs)
            exact ⟨c, List.mem_cons_of_mem _ hcrem, hxc⟩
      · rintro ⟨c, hc, hxc⟩
        simp only [Cs', List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hmerged.subset x hxc
        · obtain ⟨hcCs, _, _⟩ := hrest_sub c hc'
          obtain ⟨hd1, hd2⟩ := hrest_disj c hc'
          exact (isCycle_glue_disjoint hb₁ hb₂ hne hno12 hno21 hno11 hno22
            (hCs.all_cycles c hcCs) (fun h => hd1 b₁ h hb₁c₁) (fun h => hd2 b₂ h hb₂c₂)).subset x hxc
    · rw [List.pairwise_cons]
      refine ⟨?_, (hCs.pairwise_disjoint.sublist List.erase_sublist).sublist List.erase_sublist⟩
      intro c hc x hxm hxc
      obtain ⟨hd1, hd2⟩ := hrest_disj c hc
      simp only [List.mem_append] at hxm
      rcases hxm with hx1 | hx2
      · exact hd1 x hxc ((hr₁set x).mp (List.mem_cons_of_mem b₁ hx1))
      · exact hd2 x hxc ((hr₂set x).mp (List.mem_cons_of_mem b₂ hx2))
  have hlen_eq : Cs'.length = cycleCount g := cycleCount_eq_of_isCycleDecomp hCs'_decomp
  have hc₂_in_erase : c₂ ∈ Cs.erase c₁ := (List.mem_erase_of_ne hc₁ne₂.symm).mpr hc₂Cs
  have hlen1 : (Cs.erase c₁).length = Cs.length - 1 := List.length_erase_of_mem hc₁Cs
  have hlen2 : restCs.length = (Cs.erase c₁).length - 1 := List.length_erase_of_mem hc₂_in_erase
  have hpos1 : 0 < Cs.length := List.length_pos_of_mem hc₁Cs
  have hpos2 : 0 < (Cs.erase c₁).length := List.length_pos_of_mem hc₂_in_erase
  have hCs'_len : Cs'.length = restCs.length + 1 := rfl
  change cycleCount g + 1 = Cs.length
  omega

/-- **Lemma 1 (Splitting Case):** If `b₁, b₂` lie in the same cycle of `π`, then
    `cycleCount (gluePerm π b₁ b₂) = cycleCount π + 1`. -/
theorem cycleCount_glue_same (π : FinPerm α) (b₁ b₂ : α)
    (hb₁ : b₁ ∈ π.dom) (hb₂ : b₂ ∈ π.dom) (hne : b₁ ≠ b₂)
    (hno12 : π.f b₁ ≠ b₂) (hno21 : π.f b₂ ≠ b₁)
    (hno11 : π.f b₁ ≠ b₁) (hno22 : π.f b₂ ≠ b₂)
    (hsame : SameCycle π b₁ b₂) :
    cycleCount (gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22) = cycleCount π + 1 := by
  let g := gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22
  let Cs := cycleDecomp π
  have hCs := cycleDecomp_isCycleDecomp π
  obtain ⟨c, hcCs, hb₁c⟩ := (hCs.cover b₁).mp hb₁
  have hcyc := hCs.all_cycles c hcCs
  have hb₂c : b₂ ∈ c := by
    obtain ⟨n, rfl⟩ := hsame
    exact isCycle_iter_mem hcyc hb₁c n
  obtain ⟨r, hrcyc, hrset, _⟩ := isCycle_rotate_to hcyc hb₁c
  have hb₂_in_r : b₂ ∈ r := by
    have h := (hrset b₂).mpr hb₂c
    simp only [List.mem_cons, hne.symm, false_or] at h
    exact h
  obtain ⟨r₁, r₂, hrEq⟩ := List.append_of_mem hb₂_in_r
  have hrnd : (b₁ :: (r₁ ++ b₂ :: r₂)).Nodup := hrEq ▸ hrcyc.nodup
  have hch_all : IsChain π.f ((b₁ :: r₁) ++ (b₂ :: r₂)) := by
    have := hrEq ▸ hrcyc.chain
    simpa using this
  obtain ⟨hch1, hch2, hlink12⟩ := isChain_split hch_all
  have hr₁ne : r₁ ≠ [] := by
    intro h; subst h; exact hno12 (hlink12 (by simp) (by simp))
  have hr₂ne : r₂ ≠ [] := by
    intro h; subst h
    have hwr := hrcyc.wrap (by simp)
    have hlast : (b₁ :: r).getLast (by simp) = b₂ := by
      have h1 : b₁ :: r = (b₁ :: r₁) ++ [b₂] := by rw [hrEq]; rfl
      have hne' : (b₁ :: r₁) ++ [b₂] ≠ [] := by simp
      have h2 := getLast_append_singleton_aux (b₁ :: r₁) b₂ hne'
      grind
    rw [hlast] at hwr
    exact hno21 hwr
  have hb₁_not_r : b₁ ∉ r₁ ++ b₂ :: r₂ := (List.nodup_cons.mp hrnd).1
  have hr_nd : (r₁ ++ b₂ :: r₂).Nodup := (List.nodup_cons.mp hrnd).2
  have hb₁_not_r₁ : b₁ ∉ r₁ := fun h => hb₁_not_r (List.mem_append_left _ h)
  have hb₁_not_r₂ : b₁ ∉ r₂ := fun h => hb₁_not_r (List.mem_append_right _ (List.mem_cons_of_mem b₂ h))
  have hr1_disj_r2' := (List.nodup_append.mp hr_nd)
  have hb₂_not_r₂ : b₂ ∉ r₂ := (List.nodup_cons.mp hr1_disj_r2'.2.1).1
  have hb₂_not_r₁ : b₂ ∉ r₁ := fun h => hr1_disj_r2'.2.2 b₂ h b₂ (by simp) rfl
  have hr₁_disj_r₂ : ∀ x, x ∈ r₁ → x ∉ r₂ := fun x hx1 hx2 =>
    hr1_disj_r2'.2.2 x hx1 x (List.mem_cons_of_mem b₂ hx2) rfl
  have hstep_dropLast : ∀ (l : List α), IsChain π.f l → ∀ u ∈ l.dropLast, π.f u ∈ l := by
    intro l
    induction l with
    | nil => intro _ _ hu; simp at hu
    | cons a t ih =>
      intro hcl u hu
      cases t with
      | nil => simp [List.dropLast] at hu
      | cons b s =>
        simp only [List.dropLast_cons_of_ne_nil (by simp : b :: s ≠ []), List.mem_cons] at hu
        rcases hu with rfl | hu'
        · rw [hcl.1]; simp
        · exact List.mem_cons_of_mem a (ih hcl.2 u hu')
  have hr₁_cyc : IsCycle g r₁ := by
    have h1_hd : π.f b₁ = r₁.head hr₁ne := by
      cases r₁ with
      | nil => exact absurd rfl hr₁ne
      | cons a s => exact hch1.1
    have h1_last : π.f (r₁.getLast hr₁ne) = b₂ := by
      have h := hlink12 (by simp) (by simp)
      have hgl : (b₁ :: r₁).getLast (by simp) = r₁.getLast hr₁ne := by
        cases r₁ with
        | nil => exact absurd rfl hr₁ne
        | cons a s => rfl
      rw [hgl] at h; exact h
    have hch_r₁ : IsChain π.f r₁ := by
      cases r₁ with
      | nil => trivial
      | cons a s => exact hch1.2
    refine ⟨hr₁ne, hr1_disj_r2'.1, ?_, ?_, ?_⟩
    · intro x hx
      have hne1 : x ≠ b₁ := fun h => hb₁_not_r₁ (h ▸ hx)
      have hne2 : x ≠ b₂ := fun h => hb₂_not_r₁ (h ▸ hx)
      exact List.mem_filter.mpr ⟨hrcyc.subset x (List.mem_cons_of_mem b₁ (hrEq ▸ List.mem_append_left _ hx)),
        decide_eq_true ⟨hne1, hne2⟩⟩
    · apply isChain_map_eq hch_r₁
      intro x hx
      have hfx := hstep_dropLast r₁ hch_r₁ x hx
      have hne1 : π.f x ≠ b₁ := fun h => hb₁_not_r₁ (h ▸ hfx)
      have hne2 : π.f x ≠ b₂ := fun h => hb₂_not_r₁ (h ▸ hfx)
      simp [g, gluePerm, hne1, hne2]
    · intro _
      simp only [g, gluePerm, h1_last, hne.symm, ↓reduceIte, h1_hd]
  have hr₂_cyc : IsCycle g r₂ := by
    have h2_hd : π.f b₂ = r₂.head hr₂ne := by
      cases r₂ with
      | nil => exact absurd rfl hr₂ne
      | cons a s => exact hch2.1
    have h2_last : π.f (r₂.getLast hr₂ne) = b₁ := by
      have hwr := hrcyc.wrap (by simp)
      have hgl : (b₁ :: r).getLast (by simp) = r₂.getLast hr₂ne := by
        have h1 : b₁ :: r = (b₁ :: r₁ ++ [b₂]) ++ r₂ := by rw [hrEq]; simp
        have h2 := List.getLast_append_of_ne_nil (l := b₁ :: r₁ ++ [b₂]) (l' := r₂) (by simp) hr₂ne
        grind
      rw [hgl] at hwr; exact hwr
    have hch_r₂ : IsChain π.f r₂ := by
      cases r₂ with
      | nil => trivial
      | cons a s => exact hch2.2
    refine ⟨hr₂ne, (List.nodup_cons.mp hr1_disj_r2'.2.1).2, ?_, ?_, ?_⟩
    · intro x hx
      have hne1 : x ≠ b₁ := fun h => hb₁_not_r₂ (h ▸ hx)
      have hne2 : x ≠ b₂ := fun h => hb₂_not_r₂ (h ▸ hx)
      exact List.mem_filter.mpr ⟨hrcyc.subset x (List.mem_cons_of_mem b₁ (hrEq ▸ List.mem_append_right _ (List.mem_cons_of_mem b₂ hx))),
        decide_eq_true ⟨hne1, hne2⟩⟩
    · apply isChain_map_eq hch_r₂
      intro x hx
      have hfx := hstep_dropLast r₂ hch_r₂ x hx
      have hne1 : π.f x ≠ b₁ := fun h => hb₁_not_r₂ (h ▸ hfx)
      have hne2 : π.f x ≠ b₂ := fun h => hb₂_not_r₂ (h ▸ hfx)
      simp [g, gluePerm, hne1, hne2]
    · intro _
      simp only [g, gluePerm, h2_last, ↓reduceIte, h2_hd]
  let restCs := Cs.erase c
  let Cs' := r₁ :: r₂ :: restCs
  have hCs_nd : Cs.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact hCs.pairwise_disjoint.imp_of_mem fun {u v} hu _ hd heq => by
      subst heq
      have hne' := (hCs.all_cycles u hu).ne_nil
      exact hd (u.head hne') (List.head_mem hne') (List.head_mem hne')
  have hrest_disj : ∀ d ∈ restCs, d ∈ Cs ∧ ∀ x, x ∈ d → x ∉ c := by
    intro d hd
    have hd' : d ∈ Cs.erase c := hd
    have hdCs : d ∈ Cs := List.mem_of_mem_erase hd'
    have hdne : d ≠ c := fun h => not_mem_erase_of_nodup hCs_nd (h ▸ hd')
    exact ⟨hdCs, pairwise_ne_mem hCs.pairwise_disjoint (fun _ _ h z hz1 hz2 => h z hz2 hz1) hdCs hcCs hdne⟩
  have hCs'_decomp : IsCycleDecomp g Cs' := by
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      simp only [Cs', List.mem_cons] at hd
      rcases hd with rfl | rfl | hd'
      · exact hr₁_cyc
      · exact hr₂_cyc
      · obtain ⟨hdCs, hdisj⟩ := hrest_disj d hd'
        exact isCycle_glue_disjoint hb₁ hb₂ hne hno12 hno21 hno11 hno22
          (hCs.all_cycles d hdCs) (fun h => hdisj b₁ h hb₁c) (fun h => hdisj b₂ h hb₂c)
    · intro x
      constructor
      · intro hx
        obtain ⟨hxdom, hne12⟩ := List.mem_filter.mp hx
        obtain ⟨hxne1, hxne2⟩ := of_decide_eq_true hne12
        obtain ⟨d, hdCs, hxd⟩ := (hCs.cover x).mp hxdom
        by_cases hdc : d = c
        · subst hdc
          have hxr : x ∈ b₁ :: r := (hrset x).mpr hxd
          rw [hrEq] at hxr
          simp only [List.mem_cons, List.mem_append, hxne1, hxne2, false_or] at hxr
          rcases hxr with hx1 | hx2
          · exact ⟨r₁, by simp [Cs'], hx1⟩
          · exact ⟨r₂, by simp [Cs'], hx2⟩
        · have hdrem : d ∈ restCs := (List.mem_erase_of_ne hdc).mpr hdCs
          exact ⟨d, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hdrem), hxd⟩
      · rintro ⟨d, hd, hxd⟩
        simp only [Cs', List.mem_cons] at hd
        rcases hd with rfl | rfl | hd'
        · exact hr₁_cyc.subset x hxd
        · exact hr₂_cyc.subset x hxd
        · obtain ⟨hdCs, hdisj⟩ := hrest_disj d hd'
          exact (isCycle_glue_disjoint hb₁ hb₂ hne hno12 hno21 hno11 hno22
            (hCs.all_cycles d hdCs) (fun h => hdisj b₁ h hb₁c) (fun h => hdisj b₂ h hb₂c)).subset x hxd
    · rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, hCs.pairwise_disjoint.sublist List.erase_sublist⟩
      · intro d hd x hx1 hxd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact hr₁_disj_r₂ x hx1 hxd
        · obtain ⟨_, hdisj⟩ := hrest_disj d hd'
          exact hdisj x hxd ((hrset x).mp (List.mem_cons_of_mem b₁ (hrEq ▸ List.mem_append_left _ hx1)))
      · intro d hd x hx2 hxd
        obtain ⟨_, hdisj⟩ := hrest_disj d hd
        exact hdisj x hxd ((hrset x).mp (List.mem_cons_of_mem b₁ (hrEq ▸ List.mem_append_right _ (List.mem_cons_of_mem b₂ hx2))))
  have hlen_eq : Cs'.length = cycleCount g := cycleCount_eq_of_isCycleDecomp hCs'_decomp
  have hlen1 : restCs.length = Cs.length - 1 := List.length_erase_of_mem hcCs
  have hpos : 0 < Cs.length := List.length_pos_of_mem hcCs
  have hCs'_len : Cs'.length = restCs.length + 2 := rfl
  change cycleCount g = Cs.length + 1
  omega

/-- **Lemma 1 (Combined Single-Pane Gluing–Transposition Principle):**
    Gluing a single pair `(b₁, b₂)` changes `cycleCount` by exact `±1`. -/
theorem cycleCount_glue_pm_one (π : FinPerm α) (b₁ b₂ : α)
    (hb₁ : b₁ ∈ π.dom) (hb₂ : b₂ ∈ π.dom) (hne : b₁ ≠ b₂)
    (hno12 : π.f b₁ ≠ b₂) (hno21 : π.f b₂ ≠ b₁)
    (hno11 : π.f b₁ ≠ b₁) (hno22 : π.f b₂ ≠ b₂) :
    cycleCount (gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22) + 1 = cycleCount π ∨
    cycleCount (gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22) = cycleCount π + 1 := by
  by_cases h : SameCycle π b₁ b₂
  · exact Or.inr (cycleCount_glue_same π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22 h)
  · exact Or.inl (cycleCount_glue_diff π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22 h)

theorem cycleCount_glue_parity (π : FinPerm α) (b₁ b₂ : α)
    (hb₁ : b₁ ∈ π.dom) (hb₂ : b₂ ∈ π.dom) (hne : b₁ ≠ b₂)
    (hno12 : π.f b₁ ≠ b₂) (hno21 : π.f b₂ ≠ b₁)
    (hno11 : π.f b₁ ≠ b₁) (hno22 : π.f b₂ ≠ b₂) :
    cycleCount (gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22) % 2 =
      (cycleCount π + 1) % 2 := by
  rcases cycleCount_glue_pm_one π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22 with h | h <;> omega

theorem cycleCount_glue_le (π : FinPerm α) (b₁ b₂ : α)
    (hb₁ : b₁ ∈ π.dom) (hb₂ : b₂ ∈ π.dom) (hne : b₁ ≠ b₂)
    (hno12 : π.f b₁ ≠ b₂) (hno21 : π.f b₂ ≠ b₁)
    (hno11 : π.f b₁ ≠ b₁) (hno22 : π.f b₂ ≠ b₂) :
    cycleCount (gluePerm π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22) ≤ cycleCount π + 1 := by
  rcases cycleCount_glue_pm_one π b₁ b₂ hb₁ hb₂ hne hno12 hno21 hno11 hno22 with h | h <;> omega

/-- `cycleCount` is invariant under extensional equality of `FinPerm`. -/
theorem cycleCount_eq_of_ext {π₁ π₂ : FinPerm α}
    (hdom : ∀ x, x ∈ π₁.dom ↔ x ∈ π₂.dom)
    (hf : ∀ x ∈ π₁.dom, π₁.f x = π₂.f x) :
    cycleCount π₁ = cycleCount π₂ := by
  have hCs₁ := cycleDecomp_isCycleDecomp π₁
  have hCs₂ : IsCycleDecomp π₂ (cycleDecomp π₁) := by
    refine ⟨?_, ?_, hCs₁.pairwise_disjoint⟩
    · intro c hc
      have h := hCs₁.all_cycles c hc
      refine ⟨h.ne_nil, h.nodup, fun x hx => (hdom x).mp (h.subset x hx), ?_, ?_⟩
      · exact isChain_map_eq h.chain (fun x hx => (hf x (h.subset x (mem_of_mem_dropLast_aux hx))).symm)
      · intro hne
        rw [← hf _ (h.subset _ (List.getLast_mem hne))]
        exact h.wrap hne
    · intro x
      rw [← hdom x]
      exact hCs₁.cover x
  exact cycleCount_eq_of_isCycleDecomp hCs₂

/-- Sum of cycle lengths equals `π.dom.length`. -/
theorem sum_cycle_lengths (π : FinPerm α) :
    ((cycleDecomp π).map List.length).sum = π.dom.length := by
  have hCs := cycleDecomp_isCycleDecomp π
  have hflat_nd : (cycleDecomp π).flatten.Nodup := by
    have haux : ∀ (Cs : List (List α)),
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
        refine ⟨hnd c (by simp), ih (fun d hd => hnd d (List.mem_cons_of_mem c hd)) hpw.2, ?_⟩
        intro a ha b hb heq
        subst heq
        obtain ⟨d, hd, had⟩ := List.mem_flatten.mp hb
        exact hpw.1 d hd a ha had
    exact haux (cycleDecomp π) (fun c hc => (hCs.all_cycles c hc).nodup) hCs.pairwise_disjoint
  have hlen_flat : ((cycleDecomp π).map List.length).sum = (cycleDecomp π).flatten.length := by
    have haux_len : ∀ (Cs : List (List α)), (Cs.map List.length).sum = Cs.flatten.length := by
      intro Cs
      induction Cs with
      | nil => rfl
      | cons c rest ih =>
        rw [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]
    exact haux_len (cycleDecomp π)
  rw [hlen_flat]
  have hmem : ∀ x, x ∈ (cycleDecomp π).flatten ↔ x ∈ π.dom := by
    intro x
    rw [List.mem_flatten, hCs.cover]
  exact Nat.le_antisymm
    (length_le_of_inj_map _ _ hflat_nd id (fun x hx => (hmem x).mp hx) (fun _ _ _ _ h => h))
    (length_le_of_inj_map _ _ π.nodup id (fun x hx => (hmem x).mpr hx) (fun _ _ _ _ h => h))

/-- If every cycle of `π` has length `≥ k`, then `k * cycleCount π ≤ π.dom.length`. -/
theorem mul_cycleCount_le_dom_length (π : FinPerm α) (k : Nat)
    (hmin : ∀ c ∈ cycleDecomp π, k ≤ c.length) :
    k * cycleCount π ≤ π.dom.length := by
  rw [← sum_cycle_lengths π]
  unfold cycleCount
  have haux : ∀ (Cs : List (List α)), (∀ c ∈ Cs, k ≤ c.length) →
      k * Cs.length ≤ (Cs.map List.length).sum := by
    intro Cs
    induction Cs with
    | nil => intro _; simp
    | cons c rest ih =>
      intro h
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
      have h1 := h c (by simp)
      have h2 := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
      omega
  exact haux (cycleDecomp π) hmin

end WithDecEq

end FinPerm

/-! ## Section 2: Square-Grid Billiard Assemblies ($\mathcal{G}_4$) -/

/-- A unit square cell `(x, y) ∈ ℤ²` representing `[x, x+1] × [y, y+1]`. -/
abbrev SqCell := Int × Int

/-- A square-grid cell is black iff `(x + y) % 2 = 0` (checkerboard coloring). -/
def sqIsBlack (c : SqCell) : Bool :=
  (c.1 + c.2) % 2 == 0

/-- The 4 edges of a unit square, indexed clockwise: `0 = N, 1 = E, 2 = S, 3 = W`. -/
abbrev SqSide := Fin 4

/-- A directed boundary/internal pane `(cell, side)` on a unit square. -/
abbrev SqPane := SqCell × SqSide

/-- Canonical representation of an undirected square-grid internal edge:
    - `isHoriz = true`: horizontal edge between `(x, y)` (side `N = 0`) and `(x, y+1)` (side `S = 2`).
    - `isHoriz = false`: vertical edge between `(x, y)` (side `E = 1`) and `(x+1, y)` (side `W = 3`). -/
structure SqEdge where
  x : Int
  y : Int
  isHoriz : Bool
  deriving DecidableEq, Repr

def SqEdge.pane1 (e : SqEdge) : SqPane :=
  if e.isHoriz then ((e.x, e.y), 0) else ((e.x, e.y), 1)

def SqEdge.pane2 (e : SqEdge) : SqPane :=
  if e.isHoriz then ((e.x, e.y + 1), 2) else ((e.x + 1, e.y), 3)

def sqPaneEdge (p : SqPane) : SqEdge :=
  match p.2.val with
  | 0 => ⟨p.1.1, p.1.2, true⟩
  | 1 => ⟨p.1.1, p.1.2, false⟩
  | 2 => ⟨p.1.1, p.1.2 - 1, true⟩
  | _ => ⟨p.1.1 - 1, p.1.2, false⟩

def sqOppPane (p : SqPane) : SqPane :=
  match p.2.val with
  | 0 => ((p.1.1, p.1.2 + 1), 2)
  | 1 => ((p.1.1 + 1, p.1.2), 3)
  | 2 => ((p.1.1, p.1.2 - 1), 0)
  | _ => ((p.1.1 - 1, p.1.2), 1)

theorem sqOppPane_invol (p : SqPane) : sqOppPane (sqOppPane p) = p := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  match d, hd with
  | 0, _ => simp [sqOppPane]
  | 1, _ => simp [sqOppPane]
  | 2, _ => simp [sqOppPane]
  | 3, _ => simp [sqOppPane]

theorem sqPaneEdge_opp (p : SqPane) : sqPaneEdge (sqOppPane p) = sqPaneEdge p := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  match d, hd with
  | 0, _ => simp [sqOppPane, sqPaneEdge]
  | 1, _ => simp [sqOppPane, sqPaneEdge]
  | 2, _ => simp [sqOppPane, sqPaneEdge]
  | 3, _ => simp [sqOppPane, sqPaneEdge]

theorem sqOppPane_ne (p : SqPane) : sqOppPane p ≠ p := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  match d, hd with
  | 0, _ => simp [sqOppPane]
  | 1, _ => simp [sqOppPane]
  | 2, _ => simp [sqOppPane]
  | 3, _ => simp [sqOppPane]

theorem sqEdge_pane1_opp (e : SqEdge) : sqOppPane e.pane1 = e.pane2 := by
  cases e with | mk x y h => cases h <;> simp [SqEdge.pane1, SqEdge.pane2, sqOppPane]

theorem sqEdge_pane2_opp (e : SqEdge) : sqOppPane e.pane2 = e.pane1 := by
  rw [← sqEdge_pane1_opp, sqOppPane_invol]

theorem sqPaneEdge_pane1 (e : SqEdge) : sqPaneEdge e.pane1 = e := by
  cases e with | mk x y h => cases h <;> simp [SqEdge.pane1, sqPaneEdge]

theorem sqPaneEdge_pane2 (e : SqEdge) : sqPaneEdge e.pane2 = e := by
  rw [← sqEdge_pane1_opp, sqPaneEdge_opp, sqPaneEdge_pane1]

theorem sqPaneEdge_eq_iff (p : SqPane) (e : SqEdge) :
    sqPaneEdge p = e ↔ p = e.pane1 ∨ p = e.pane2 := by
  constructor
  · intro h
    subst h
    rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
    match d, hd with
    | 0, _ => exact Or.inl (by simp [sqPaneEdge, SqEdge.pane1])
    | 1, _ => exact Or.inl (by simp [sqPaneEdge, SqEdge.pane1])
    | 2, _ => exact Or.inr (by simp [sqPaneEdge, SqEdge.pane2])
    | 3, _ => exact Or.inr (by simp [sqPaneEdge, SqEdge.pane2])
  · rintro (rfl | rfl)
    · exact sqPaneEdge_pane1 e
    · exact sqPaneEdge_pane2 e

def sqCellExit (p : SqPane) : SqPane :=
  if sqIsBlack p.1 then
    (p.1, ⟨(p.2.val + 3) % 4, Nat.mod_lt _ (by omega)⟩)
  else
    (p.1, ⟨(p.2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)

def sqCellEnter (p : SqPane) : SqPane :=
  if sqIsBlack p.1 then
    (p.1, ⟨(p.2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)
  else
    (p.1, ⟨(p.2.val + 3) % 4, Nat.mod_lt _ (by omega)⟩)

theorem sqCellEnter_exit (p : SqPane) : sqCellEnter (sqCellExit p) = p := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  unfold sqCellEnter sqCellExit
  cases h : sqIsBlack (x, y) <;>
    (simp only [h, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, Fin.ext_iff, true_and]; omega)

theorem sqCellExit_enter (p : SqPane) : sqCellExit (sqCellEnter p) = p := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  unfold sqCellEnter sqCellExit
  cases h : sqIsBlack (x, y) <;>
    (simp only [h, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, Fin.ext_iff, true_and]; omega)

/-- Twice the midpoint coordinates of a square-grid pane in `ℤ²`. -/
def sqMid2 (p : SqPane) : Int × Int :=
  match p.2.val with
  | 0 => (2 * p.1.1 + 1, 2 * p.1.2 + 2)
  | 1 => (2 * p.1.1 + 2, 2 * p.1.2 + 1)
  | 2 => (2 * p.1.1 + 1, 2 * p.1.2)
  | _ => (2 * p.1.1, 2 * p.1.2 + 1)

/-- The 4 diagonal ray directions in $\mathcal{G}_4$:
    `0 = NE (1,1)`, `1 = NW (-1,1)`, `2 = SW (-1,-1)`, `3 = SE (1,-1)`. -/
def sqDirVec : Fin 4 → Int × Int
  | ⟨0, _⟩ => (1, 1)
  | ⟨1, _⟩ => (-1, 1)
  | ⟨2, _⟩ => (-1, -1)
  | ⟨3, _⟩ => (1, -1)

/-- Ray direction index `∈ Fin 4` when entering cell `p.1` from pane `p.2`. -/
def sqEnterDir (p : SqPane) : Fin 4 :=
  if sqIsBlack p.1 then
    match p.2.val with
    | 2 => 0
    | 1 => 1
    | 0 => 2
    | _ => 3
  else
    match p.2.val with
    | 3 => 0
    | 2 => 1
    | 1 => 2
    | _ => 3

theorem sqMid2_opp (p : SqPane) : sqMid2 (sqOppPane p) = sqMid2 p := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  match d, hd with
  | 0, _ => simp [sqOppPane, sqMid2]; omega
  | 1, _ => simp [sqOppPane, sqMid2]; omega
  | 2, _ => simp [sqOppPane, sqMid2]; omega
  | 3, _ => simp [sqOppPane, sqMid2]; omega

theorem sqMid2_exit (p : SqPane) :
    (sqMid2 (sqCellExit p)).1 = (sqMid2 p).1 + (sqDirVec (sqEnterDir p)).1 ∧
    (sqMid2 (sqCellExit p)).2 = (sqMid2 p).2 + (sqDirVec (sqEnterDir p)).2 := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  unfold sqCellExit sqEnterDir sqMid2 sqDirVec
  cases h : sqIsBlack (x, y) <;>
    (simp only [↓reduceIte, Bool.false_eq_true];
     match d, hd with
     | 0, _ => simp; omega
     | 1, _ => simp; omega
     | 2, _ => simp; omega
     | 3, _ => simp; omega)

theorem sqIsBlack_opp (p : SqPane) : sqIsBlack (sqOppPane p).1 = !sqIsBlack p.1 := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  unfold sqIsBlack sqOppPane
  match d, hd with
  | 0, _ =>
    by_cases h : (x + y) % 2 = 0
    · have h' : (x + (y + 1)) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (x + (y + 1)) % 2 = 0 := by omega
      simp [h, h']
  | 1, _ =>
    by_cases h : (x + y) % 2 = 0
    · have h' : (x + 1 + y) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (x + 1 + y) % 2 = 0 := by omega
      simp [h, h']
  | 2, _ =>
    by_cases h : (x + y) % 2 = 0
    · have h' : (x + (y - 1)) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (x + (y - 1)) % 2 = 0 := by omega
      simp [h, h']
  | 3, _ =>
    by_cases h : (x + y) % 2 = 0
    · have h' : (x - 1 + y) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (x - 1 + y) % 2 = 0 := by omega
      simp [h, h']

/-- Crossing an internal pane preserves the straight-line ray direction! -/
theorem sqEnterDir_cross (p : SqPane) :
    sqEnterDir (sqOppPane (sqCellExit p)) = sqEnterDir p := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  have hopp := sqIsBlack_opp (sqCellExit ((x, y), ⟨d, hd⟩))
  unfold sqEnterDir sqOppPane sqCellExit at hopp ⊢
  cases h : sqIsBlack (x, y) <;>
    (simp only [h, ↓reduceIte, Bool.false_eq_true] at hopp ⊢
     match d, hd with
     | 0, _ => simp [hopp]
     | 1, _ => simp [hopp]
     | 2, _ => simp [hopp]
     | 3, _ => simp [hopp])

/-- Specular $45^\circ$ reflection at a boundary pane turns the ray by `+1 (mod 4)` (+90°)
    on a black square and `-1 (mod 4)` (-90°) on a white square! -/
theorem sqEnterDir_reflect (p : SqPane) :
    (sqEnterDir (sqCellExit p)).val =
      if sqIsBlack p.1 then ((sqEnterDir p).val + 1) % 4
      else ((sqEnterDir p).val + 3) % 4 := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  unfold sqEnterDir sqCellExit
  cases h : sqIsBlack (x, y)
  · simp only [Bool.false_eq_true, ↓reduceIte, h]
    match d, hd with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  · simp only [↓reduceIte, h]
    match d, hd with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

private theorem sqDot_cell_gt_mid (p : SqPane) :
    (sqDirVec (sqEnterDir p)).1 * (sqMid2 p).1 +
    (sqDirVec (sqEnterDir p)).2 * (sqMid2 p).2 <
    (sqDirVec (sqEnterDir p)).1 * (2 * p.1.1 + 1) +
    (sqDirVec (sqEnterDir p)).2 * (2 * p.1.2 + 1) := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  unfold sqDirVec sqEnterDir sqMid2
  cases h : sqIsBlack (x, y)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    match d, hd with
    | 0, _ => dsimp; omega
    | 1, _ => dsimp; omega
    | 2, _ => dsimp; omega
    | 3, _ => dsimp; omega
  · simp only [↓reduceIte]
    match d, hd with
    | 0, _ => dsimp; omega
    | 1, _ => dsimp; omega
    | 2, _ => dsimp; omega
    | 3, _ => dsimp; omega

private theorem sqDot_cell_lt_exit (p : SqPane) :
    (sqDirVec (sqEnterDir p)).1 * (2 * p.1.1 + 1) +
    (sqDirVec (sqEnterDir p)).2 * (2 * p.1.2 + 1) <
    (sqDirVec (sqEnterDir p)).1 * (sqMid2 p).1 +
    (sqDirVec (sqEnterDir p)).2 * (sqMid2 p).2 + 2 := by
  rcases p with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
  unfold sqDirVec sqEnterDir sqMid2
  cases h : sqIsBlack (x, y)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    match d, hd with
    | 0, _ => dsimp; omega
    | 1, _ => dsimp; omega
    | 2, _ => dsimp; omega
    | 3, _ => dsimp; omega
  · simp only [↓reduceIte]
    match d, hd with
    | 0, _ => dsimp; omega
    | 1, _ => dsimp; omega
    | 2, _ => dsimp; omega
    | 3, _ => dsimp; omega

/-- A finite square-grid billiard assembly. -/
structure SqAssembly where
  cells : List SqCell
  cells_nodup : cells.Nodup
  glued : List SqEdge
  glued_nodup : glued.Nodup
  glued_valid : ∀ e ∈ glued, e.pane1.1 ∈ cells ∧ e.pane2.1 ∈ cells

namespace SqAssembly

def allPanes (P : SqAssembly) : List SqPane :=
  P.cells.flatMap (fun c => [(c, 0), (c, 1), (c, 2), (c, 3)])

def bdryPanes (P : SqAssembly) : List SqPane :=
  P.allPanes.filter (fun p => decide (sqPaneEdge p ∉ P.glued))

def area (P : SqAssembly) : Nat := P.cells.length
def internal (P : SqAssembly) : Nat := P.glued.length
def perim (P : SqAssembly) : Nat := P.bdryPanes.length
def blackArea (P : SqAssembly) : Nat := (P.cells.filter sqIsBlack).length
def whiteArea (P : SqAssembly) : Nat := (P.cells.filter (fun c => !sqIsBlack c)).length

theorem area_eq_black_add_white (P : SqAssembly) :
    P.area = P.blackArea + P.whiteArea := by
  unfold area blackArea whiteArea
  induction P.cells with
  | nil => rfl
  | cons c cs ih =>
    cases h : sqIsBlack c <;> simp [h] <;> omega

theorem allPanes_nodup (P : SqAssembly) : P.allPanes.Nodup := by
  unfold allPanes
  have haux : ∀ (cs : List SqCell), cs.Nodup →
      (cs.flatMap (fun c => ([(c, (0 : Fin 4)), (c, 1), (c, 2), (c, 3)] : List SqPane))).Nodup := by
    intro cs
    induction cs with
    | nil => intro _; exact List.nodup_nil
    | cons c rest ih =>
      intro hnd
      obtain ⟨hc, hrest⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨by simp, ih hrest, ?_⟩
      intro a ha b hb heq
      subst heq
      obtain ⟨c', hc', hb'⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb'
      rcases ha with rfl | rfl | rfl | rfl <;>
        (rcases hb' with h | h | h | h <;> cases h <;> exact hc hc')
  exact haux P.cells P.cells_nodup

theorem bdryPanes_nodup (P : SqAssembly) : P.bdryPanes.Nodup :=
  P.allPanes_nodup.filter _

theorem mem_allPanes_iff (P : SqAssembly) (p : SqPane) :
    p ∈ P.allPanes ↔ p.1 ∈ P.cells := by
  unfold allPanes
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact hc
  · intro hc
    refine ⟨p.1, hc, ?_⟩
    rcases p with ⟨c, ⟨d, hd⟩⟩
    match d, hd with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | 3, _ => simp

theorem mem_bdryPanes_iff (P : SqAssembly) (p : SqPane) :
    p ∈ P.bdryPanes ↔ p.1 ∈ P.cells ∧ sqPaneEdge p ∉ P.glued := by
  unfold bdryPanes
  rw [List.mem_filter, mem_allPanes_iff, decide_eq_true_iff]

/-- Exact Euler/incidence perimeter identity in $\mathcal{G}_4$: `4 * A = 2 * I + L`. -/
theorem four_area_eq_two_internal_add_perim (P : SqAssembly) :
    4 * P.area = 2 * P.internal + P.perim := by
  have hall_len : P.allPanes.length = 4 * P.area := by
    unfold allPanes area
    induction P.cells with
    | nil => rfl
    | cons _ rest ih => simp [List.flatMap_cons, ih]; omega
  have hpart : P.allPanes.length =
      (P.allPanes.filter (fun p => decide (sqPaneEdge p ∈ P.glued))).length +
      P.bdryPanes.length := by
    unfold bdryPanes
    have haux : ∀ (l : List SqPane) (f : SqPane → Bool),
        l.length = (l.filter f).length + (l.filter (fun x => !f x)).length := by
      intro l f
      induction l with
      | nil => rfl
      | cons a t ih =>
        cases h : f a <;> simp [h] <;> omega
    have h := haux P.allPanes (fun p => decide (sqPaneEdge p ∈ P.glued))
    simpa [Bool.not_eq_true'] using h
  let gluedPanes := P.glued.flatMap (fun e => [e.pane1, e.pane2])
  have hgp_len : gluedPanes.length = 2 * P.internal := by
    unfold gluedPanes internal
    induction P.glued with
    | nil => rfl
    | cons _ rest ih => simp [List.flatMap_cons, ih]; omega
  have hgp_nd : gluedPanes.Nodup := by
    unfold gluedPanes
    have haux : ∀ (es : List SqEdge), es.Nodup →
        (es.flatMap (fun e => [e.pane1, e.pane2])).Nodup := by
      intro es
      induction es with
      | nil => intro _; exact List.nodup_nil
      | cons e rest ih =>
        intro hnd
        obtain ⟨he, hrest⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        have h12 : e.pane1 ≠ e.pane2 := by
          cases e with | mk x y h => cases h <;> simp [SqEdge.pane1, SqEdge.pane2]
        refine ⟨by simp [h12], ih hrest, ?_⟩
        intro a ha b hb hab
        subst hab
        obtain ⟨e', he', ha'⟩ := List.mem_flatMap.mp hb
        have heq_e : sqPaneEdge a = e := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact sqPaneEdge_pane1 e
          · exact sqPaneEdge_pane2 e
        have heq_e' : sqPaneEdge a = e' := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with rfl | rfl
          · exact sqPaneEdge_pane1 e'
          · exact sqPaneEdge_pane2 e'
        rw [heq_e] at heq_e'
        exact he (heq_e' ▸ he')
    exact haux P.glued P.glued_nodup
  have hgp_mem : ∀ p, p ∈ gluedPanes ↔ p ∈ P.allPanes.filter (fun q => decide (sqPaneEdge q ∈ P.glued)) := by
    intro p
    rw [List.mem_filter, mem_allPanes_iff, decide_eq_true_iff]
    unfold gluedPanes
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨h1, h2⟩ := P.glued_valid e he
      rcases hp with rfl | rfl
      · exact ⟨h1, by rw [sqPaneEdge_pane1]; exact he⟩
      · exact ⟨h2, by rw [sqPaneEdge_pane2]; exact he⟩
    · rintro ⟨_, hmem⟩
      refine ⟨sqPaneEdge p, hmem, ?_⟩
      rcases (sqPaneEdge_eq_iff p (sqPaneEdge p)).mp rfl with h | h
      · exact List.mem_cons_self |> fun h' => h ▸ h'
      · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  have heq_len : (P.allPanes.filter (fun p => decide (sqPaneEdge p ∈ P.glued))).length = gluedPanes.length := by
    have hle1 := length_le_of_inj_map _ _ (P.allPanes_nodup.filter _) id
      (fun x hx => (hgp_mem x).mpr hx) (fun _ _ _ _ h => h)
    have hle2 := length_le_of_inj_map _ _ hgp_nd id
      (fun x hx => (hgp_mem x).mp hx) (fun _ _ _ _ h => h)
    omega
  unfold perim
  omega

/-- Forward ray trace inside `P` with fuel `fuel`, returning `(exitPane, numCellsTraversed)`. -/
def sqRayTraceAux (P : SqAssembly) : Nat → SqPane → Nat → SqPane × Nat
  | 0, p, k => (sqCellExit p, k + 1)
  | fuel + 1, p, k =>
    let q := sqCellExit p
    if sqPaneEdge q ∈ P.glued then
      sqRayTraceAux P fuel (sqOppPane q) (k + 1)
    else
      (q, k + 1)

/-- Backward ray trace inside `P` with fuel `fuel`. -/
def sqRayTraceInvAux (P : SqAssembly) : Nat → SqPane → SqPane
  | 0, q => sqCellEnter q
  | fuel + 1, q =>
    let p := sqCellEnter q
    if sqPaneEdge p ∈ P.glued then
      sqRayTraceInvAux P fuel (sqOppPane p)
    else
      p

def sqRay (P : SqAssembly) (p : SqPane) : SqPane :=
  (sqRayTraceAux P P.cells.length p 0).1

def sqRaySteps (P : SqAssembly) (p : SqPane) : Nat :=
  (sqRayTraceAux P P.cells.length p 0).2

def sqRayInv (P : SqAssembly) (q : SqPane) : SqPane :=
  sqRayTraceInvAux P P.cells.length q

/-- Midpoint-monotonicity invariant of `sqRayTraceAux`:
    along every step, `sqMid2` advances by `sqDirVec (sqEnterDir p)` and `sqEnterDir` is constant! -/
theorem sqRayTraceAux_mid2 (P : SqAssembly) :
    ∀ (fuel : Nat) (p : SqPane) (k : Nat),
      let res := sqRayTraceAux P fuel p k
      res.2 ≥ k + 1 ∧
      (sqMid2 res.1).1 = (sqMid2 p).1 + ((res.2 - k : Nat) : Int) * (sqDirVec (sqEnterDir p)).1 ∧
      (sqMid2 res.1).2 = (sqMid2 p).2 + ((res.2 - k : Nat) : Int) * (sqDirVec (sqEnterDir p)).2 ∧
      sqEnterDir (sqCellEnter res.1) = sqEnterDir p := by
  intro fuel
  induction fuel with
  | zero =>
    intro p k
    simp only [sqRayTraceAux, sqCellEnter_exit]
    obtain ⟨h1, h2⟩ := sqMid2_exit p
    have hsub : k + 1 - k = 1 := by omega
    refine ⟨by omega, ?_, ?_, trivial⟩
    · rw [hsub]; simp [h1]
    · rw [hsub]; simp [h2]
  | succ fuel ih =>
    intro p k
    simp only [sqRayTraceAux]
    split
    · have hih := ih (sqOppPane (sqCellExit p)) (k + 1)
      have hdir := sqEnterDir_cross p
      have hmid_opp := sqMid2_opp (sqCellExit p)
      obtain ⟨h1, h2⟩ := sqMid2_exit p
      have hge := hih.1
      have hsub : ((sqRayTraceAux P fuel (sqOppPane (sqCellExit p)) (k + 1)).2 - k : Nat) =
          ((sqRayTraceAux P fuel (sqOppPane (sqCellExit p)) (k + 1)).2 - (k + 1) : Nat) + 1 := by omega
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hih.2.1, hmid_opp, h1, hdir, hsub]
        have hm : (((sqRayTraceAux P fuel (sqOppPane (sqCellExit p)) (k + 1)).2 - (k + 1) + 1 : Nat) : Int) *
            (sqDirVec (sqEnterDir p)).1 =
            (((sqRayTraceAux P fuel (sqOppPane (sqCellExit p)) (k + 1)).2 - (k + 1) : Nat) : Int) *
            (sqDirVec (sqEnterDir p)).1 + (sqDirVec (sqEnterDir p)).1 := by
          rw [Int.natCast_add, Int.add_mul]; simp
        omega
      · rw [hih.2.2.1, hmid_opp, h2, hdir, hsub]
        have hm : (((sqRayTraceAux P fuel (sqOppPane (sqCellExit p)) (k + 1)).2 - (k + 1) + 1 : Nat) : Int) *
            (sqDirVec (sqEnterDir p)).2 =
            (((sqRayTraceAux P fuel (sqOppPane (sqCellExit p)) (k + 1)).2 - (k + 1) : Nat) : Int) *
            (sqDirVec (sqEnterDir p)).2 + (sqDirVec (sqEnterDir p)).2 := by
          rw [Int.natCast_add, Int.add_mul]; simp
        omega
      · rw [hih.2.2.2, hdir]
    · obtain ⟨h1, h2⟩ := sqMid2_exit p
      have hsub : k + 1 - k = 1 := by omega
      refine ⟨by omega, ?_, ?_, by rw [sqCellEnter_exit]⟩
      · rw [hsub]; simp [h1]
      · rw [hsub]; simp [h2]

private theorem sqRayTraceAux_terminates (P : SqAssembly) :
    ∀ (fuel : Nat) (p : SqPane) (k : Nat) (visited : List SqCell),
      p.1 ∈ P.cells →
      (∀ c ∈ visited, c ∈ P.cells) →
      visited.Nodup →
      (∀ c ∈ visited, (sqDirVec (sqEnterDir p)).1 * (2 * c.1 + 1) +
                        (sqDirVec (sqEnterDir p)).2 * (2 * c.2 + 1) <
                        (sqDirVec (sqEnterDir p)).1 * (sqMid2 p).1 +
                        (sqDirVec (sqEnterDir p)).2 * (sqMid2 p).2) →
      P.cells.length - visited.length ≤ fuel →
      (sqRayTraceAux P fuel p k).1 ∈ P.bdryPanes ∧
      (sqRayTraceAux P fuel p k).2 - k ≤ P.cells.length - visited.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro p k visited hp hsub hnd hlt hfuel
    exfalso
    have hp_not_vis : p.1 ∉ visited := fun hmem =>
      Int.lt_asymm (hlt p.1 hmem) (sqDot_cell_gt_mid p)
    have hle := length_le_of_inj_map (p.1 :: visited) P.cells
      (List.nodup_cons.mpr ⟨hp_not_vis, hnd⟩) id
      (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hp
        · exact hsub c hc')
      (fun _ _ _ _ h => h)
    simp at hle; omega
  | succ fuel ih =>
    intro p k visited hp hsub hnd hlt hfuel
    have hp_not_vis : p.1 ∉ visited := fun hmem =>
      Int.lt_asymm (hlt p.1 hmem) (sqDot_cell_gt_mid p)
    have hvis_lt : visited.length < P.cells.length := by
      have hle := length_le_of_inj_map (p.1 :: visited) P.cells
        (List.nodup_cons.mpr ⟨hp_not_vis, hnd⟩) id
        (fun c hc => by
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hp
          · exact hsub c hc')
        (fun _ _ _ _ h => h)
      simp at hle; omega
    simp only [sqRayTraceAux]
    split
    · rename_i hgl
      let q := sqCellExit p
      let p' := sqOppPane q
      have hp'_cell : p'.1 ∈ P.cells := by
        obtain ⟨h1, h2⟩ := P.glued_valid (sqPaneEdge q) hgl
        change (sqOppPane q).1 ∈ P.cells
        rcases q with ⟨⟨x, y⟩, ⟨d, hd⟩⟩
        match d, hd with
        | 0, _ => exact h2
        | 1, _ => exact h2
        | 2, _ => exact h1
        | 3, _ => exact h1
      have hih := ih p' (k + 1) (p.1 :: visited) hp'_cell
        (fun c hc => by
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hp
          · exact hsub c hc')
        (List.nodup_cons.mpr ⟨hp_not_vis, hnd⟩)
        (fun c hc => by
          have hdir : sqEnterDir p' = sqEnterDir p := sqEnterDir_cross p
          rw [hdir]
          have hmid_eq : sqMid2 p' = sqMid2 q := sqMid2_opp q
          rw [hmid_eq]
          obtain ⟨hm1, hm2⟩ := sqMid2_exit p
          have hdot_inc :
              (sqDirVec (sqEnterDir p)).1 * (sqMid2 q).1 +
              (sqDirVec (sqEnterDir p)).2 * (sqMid2 q).2 =
              (sqDirVec (sqEnterDir p)).1 * (sqMid2 p).1 +
              (sqDirVec (sqEnterDir p)).2 * (sqMid2 p).2 + 2 := by
            rw [hm1, hm2]
            rcases sqEnterDir p with ⟨d, hd⟩
            match d, hd with
            | 0, _ => simp [sqDirVec]; omega
            | 1, _ => simp [sqDirVec]; omega
            | 2, _ => simp [sqDirVec]; omega
            | 3, _ => simp [sqDirVec]; omega
          rw [hdot_inc]
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact sqDot_cell_lt_exit p
          · have := hlt c hc'; omega)
        (by simp; omega)
      have hge := (sqRayTraceAux_mid2 P fuel p' (k + 1)).1
      refine ⟨hih.1, ?_⟩
      have hlen_le : (P.sqRayTraceAux fuel p' (k + 1)).2 - (k + 1) ≤ P.cells.length - (visited.length + 1) := by
        simpa using hih.2
      change (P.sqRayTraceAux fuel p' (k + 1)).2 - k ≤ P.cells.length - visited.length
      omega
    · rename_i hngl
      refine ⟨?_, by omega⟩
      rw [mem_bdryPanes_iff]
      have hcell : (sqCellExit p).1 = p.1 := by
        unfold sqCellExit; cases sqIsBlack p.1 <;> rfl
      exact ⟨hcell ▸ hp, hngl⟩

theorem sqRay_maps_to (P : SqAssembly) {p : SqPane} (hp : p ∈ P.bdryPanes) :
    P.sqRay p ∈ P.bdryPanes :=
  (sqRayTraceAux_terminates P P.cells.length p 0 []
    ((mem_bdryPanes_iff P p).mp hp).1
    (fun _ h => by simp at h) List.nodup_nil (fun _ h => by simp at h) (by simp)).1

theorem sqRay_steps_le (P : SqAssembly) {p : SqPane} (hp : p ∈ P.bdryPanes) :
    1 ≤ P.sqRaySteps p ∧ P.sqRaySteps p ≤ P.cells.length := by
  have h1 := (sqRayTraceAux_mid2 P P.cells.length p 0).1
  have h2 := (sqRayTraceAux_terminates P P.cells.length p 0 []
    ((mem_bdryPanes_iff P p).mp hp).1
    (fun _ h => by simp at h) List.nodup_nil (fun _ h => by simp at h) (by simp)).2
  unfold sqRaySteps
  simp at h2
  omega

/-- Midpoint displacement formula for `P.sqRay p`. -/
theorem sqRay_mid2 (P : SqAssembly) (p : SqPane) :
    (sqMid2 (P.sqRay p)).1 = (sqMid2 p).1 + (P.sqRaySteps p : Int) * (sqDirVec (sqEnterDir p)).1 ∧
    (sqMid2 (P.sqRay p)).2 = (sqMid2 p).2 + (P.sqRaySteps p : Int) * (sqDirVec (sqEnterDir p)).2 ∧
    sqEnterDir (sqCellEnter (P.sqRay p)) = sqEnterDir p := by
  have h := sqRayTraceAux_mid2 P P.cells.length p 0
  unfold sqRay sqRaySteps
  simpa using h.2

/-- **No-Interior-Loop Property ($\mathcal{G}_4$):**
    1. No ray exits at its own starting pane (`sqRay P p ≠ p`).
    2. No ray exits at the opposite pane of the same grid segment (`sqRay P p ≠ sqOppPane p`). -/
theorem sq_no_interior_loop (P : SqAssembly) {p : SqPane} (hp : p ∈ P.bdryPanes) :
    P.sqRay p ≠ p ∧ P.sqRay p ≠ sqOppPane p := by
  obtain ⟨h1, _, _⟩ := sqRay_mid2 P p
  have hpos := (sqRay_steps_le P hp).1
  have hne_mid : sqMid2 (P.sqRay p) ≠ sqMid2 p := by
    intro heq
    have hx : (sqMid2 (P.sqRay p)).1 = (sqMid2 p).1 := congrArg Prod.fst heq
    rw [h1] at hx
    cases hdir : sqEnterDir p with
    | mk d hd =>
      rw [hdir] at hx
      match d, hd with
      | 0, _ => simp [sqDirVec] at hx; omega
      | 1, _ => simp [sqDirVec] at hx; omega
      | 2, _ => simp [sqDirVec] at hx; omega
      | 3, _ => simp [sqDirVec] at hx; omega
  exact ⟨fun h => hne_mid (congrArg sqMid2 h),
         fun h => hne_mid ((congrArg sqMid2 h).trans (sqMid2_opp p))⟩

/-- Exact reversibility of `sqRayTraceAux` and `sqRayTraceInvAux`. -/
private theorem sqRayTraceInvAux_of_fwd (P : SqAssembly) :
    ∀ (f₁ : Nat) (p : SqPane) (k : Nat) (d : Nat),
      sqRayTraceInvAux P (((sqRayTraceAux P f₁ p k).2 - k) + d) (sqRayTraceAux P f₁ p k).1 =
        if sqPaneEdge p ∈ P.glued then sqRayTraceInvAux P d (sqOppPane p) else p := by
  intro f₁
  induction f₁ with
  | zero =>
    intro p k d
    simp only [sqRayTraceAux]
    have hsub : k + 1 - k + d = d + 1 := by omega
    rw [hsub]
    simp [sqRayTraceInvAux, sqCellEnter_exit]
  | succ f₁ ih =>
    intro p k d
    simp only [sqRayTraceAux]
    split
    · rename_i hgl
      let p' := sqOppPane (sqCellExit p)
      have hge := (sqRayTraceAux_mid2 P f₁ p' (k + 1)).1
      have hsub : (sqRayTraceAux P f₁ p' (k + 1)).2 - k + d =
          ((sqRayTraceAux P f₁ p' (k + 1)).2 - (k + 1)) + (d + 1) := by omega
      rw [hsub, ih p' (k + 1) (d + 1)]
      have hgl' : sqPaneEdge p' ∈ P.glued := by
        simpa [p', sqPaneEdge_opp] using hgl
      simp only [hgl', ↓reduceIte, p', sqOppPane_invol]
      simp [sqRayTraceInvAux, sqCellEnter_exit]
    · have hsub : k + 1 - k + d = d + 1 := by omega
      rw [hsub]
      simp [sqRayTraceInvAux, sqCellEnter_exit]

theorem sqRay_left_inv (P : SqAssembly) {p : SqPane} (hp : p ∈ P.bdryPanes) :
    P.sqRayInv (P.sqRay p) = p := by
  have hle := (sqRay_steps_le P hp).2
  have hngl := ((mem_bdryPanes_iff P p).mp hp).2
  have h := sqRayTraceInvAux_of_fwd P P.cells.length p 0 (P.cells.length - P.sqRaySteps p)
  have hsum : (P.sqRayTraceAux P.cells.length p 0).2 - 0 + (P.cells.length - P.sqRaySteps p) =
      P.cells.length := by
    unfold sqRaySteps at *; omega
  rw [hsum] at h
  simpa [sqRayInv, sqRay, hngl] using h

/-- The exact finite billiard permutation `π_P` on `∂P` for a square-grid assembly `P`. -/
def billiardPerm (P : SqAssembly) : FinPerm SqPane :=
  FinPerm.ofLeftInv P.bdryPanes P.bdryPanes_nodup P.sqRay P.sqRayInv
    (fun _ hp => P.sqRay_maps_to hp) (fun _ hp => P.sqRay_left_inv hp)

/-- The billiard cycle count `c(P)` of a square-grid assembly `P`. -/
def cycleCount (P : SqAssembly) : Nat :=
  FinPerm.cycleCount P.billiardPerm

/-- Glue a single unglued internal edge `e` into `P`. -/
def glueEdge (P : SqAssembly) (e : SqEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) : SqAssembly where
  cells := P.cells
  cells_nodup := P.cells_nodup
  glued := e :: P.glued
  glued_nodup := List.nodup_cons.mpr ⟨he, P.glued_nodup⟩
  glued_valid := fun e' he' => by
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact ⟨h1, h2⟩
    · exact P.glued_valid e' hmem

/-- Fuel independence of `sqRayTraceAux` once the ray exits `P.glued`. -/
private theorem sqRayTraceAux_fuel_irrel (P : SqAssembly) :
    ∀ (f₁ f₂ : Nat) (p : SqPane) (k : Nat),
      sqPaneEdge (sqRayTraceAux P f₁ p k).1 ∉ P.glued →
      f₁ ≤ f₂ →
      (sqRayTraceAux P f₂ p k).1 = (sqRayTraceAux P f₁ p k).1 := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ p k hngl _
    cases f₂ with
    | zero => rfl
    | succ f₂ =>
      simp only [sqRayTraceAux] at hngl ⊢
      simp [hngl]
  | succ f₁ ih =>
    intro f₂ p k hngl hle
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [sqRayTraceAux] at hngl ⊢
      split at hngl
      · rename_i hgl
        simp only [hgl, ↓reduceIte]
        exact ih f₂ (sqOppPane (sqCellExit p)) (k + 1) hngl (by omega)
      · rename_i hgl
        simp [hgl]

/-- Single-pane gluing ray equation: gluing `e` into `P` modifies `sqRay` exactly as `gluePerm`! -/
theorem sqRay_glueEdge (P : SqAssembly) (e : SqEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) :
    ∀ p ∈ (P.glueEdge e he h1 h2).bdryPanes,
      (P.glueEdge e he h1 h2).sqRay p =
        if P.sqRay p = e.pane1 then P.sqRay e.pane2
        else if P.sqRay p = e.pane2 then P.sqRay e.pane1
        else P.sqRay p := by
  let Q := P.glueEdge e he h1 h2
  have hb₁ : e.pane1 ∈ P.bdryPanes := (mem_bdryPanes_iff P _).mpr ⟨h1, by rw [sqPaneEdge_pane1]; exact he⟩
  have hb₂ : e.pane2 ∈ P.bdryPanes := (mem_bdryPanes_iff P _).mpr ⟨h2, by rw [sqPaneEdge_pane2]; exact he⟩
  have hno1 := P.sq_no_interior_loop hb₁
  have hno2 := P.sq_no_interior_loop hb₂
  rw [sqEdge_pane1_opp] at hno1
  rw [sqEdge_pane2_opp] at hno2
  -- First, for any `q ∈ P.bdryPanes` with `P.sqRay q ∉ {e.pane1, e.pane2}`,
  -- tracing in `Q` with any fuel `≥ f` matches tracing in `P` with fuel `f`!
  have hsame_stop : ∀ (f₁ f₂ : Nat) (p : SqPane) (k : Nat),
      sqPaneEdge (sqRayTraceAux P f₁ p k).1 ∉ P.glued →
      sqPaneEdge (sqRayTraceAux P f₁ p k).1 ≠ e →
      f₁ ≤ f₂ →
      (sqRayTraceAux Q f₂ p k).1 = (sqRayTraceAux P f₁ p k).1 := by
    intro f₁
    induction f₁ with
    | zero =>
      intro f₂ p k hngl hne _
      cases f₂ with
      | zero => rfl
      | succ f₂ =>
        simp only [sqRayTraceAux] at hngl hne ⊢
        have hnotQ : sqPaneEdge (sqCellExit p) ∉ Q.glued := by
          simp [Q, glueEdge, hngl, hne]
        simp [hnotQ]
    | succ f₁ ih =>
      intro f₂ p k hngl hne hle
      cases f₂ with
      | zero => omega
      | succ f₂ =>
        by_cases hgl : sqPaneEdge (sqCellExit p) ∈ P.glued
        · have hglQ : sqPaneEdge (sqCellExit p) ∈ Q.glued := List.mem_cons_of_mem e hgl
          simp only [sqRayTraceAux, hgl, ↓reduceIte] at hngl hne ⊢
          simp only [hglQ, ↓reduceIte]
          exact ih f₂ (sqOppPane (sqCellExit p)) (k + 1) hngl hne (by omega)
        · simp only [sqRayTraceAux, hgl, ↓reduceIte] at hngl hne ⊢
          have hnotQ : sqPaneEdge (sqCellExit p) ∉ Q.glued := by
            simp [Q, glueEdge, hgl, hne]
          simp [hnotQ]
  -- Shift invariance in `k` for the exit pane of `sqRayTraceAux`.
  have hshift : ∀ (f : Nat) (q : SqPane) (k₁ k₂ : Nat),
      (sqRayTraceAux Q f q k₁).1 = (sqRayTraceAux Q f q k₂).1 := by
    intro f
    induction f with
    | zero => intro _ _ _; rfl
    | succ f ihf =>
      intro q k₁ k₂; simp only [sqRayTraceAux]
      split
      · exact ihf _ _ _
      · rfl
  -- Helper: when `sqCellExit p` hits `e.pane1`, `e.pane2`, or neither in `Q`.
  have hstop_case : ∀ (f : Nat) (p : SqPane) (k : Nat),
      P.cells.length ≤ f →
      sqPaneEdge (sqCellExit p) ∉ P.glued →
      (sqRayTraceAux Q (f + 1) p k).1 =
        if sqCellExit p = e.pane1 then P.sqRay e.pane2
        else if sqCellExit p = e.pane2 then P.sqRay e.pane1
        else sqCellExit p := by
    intro f p k hf hngl
    simp only [sqRayTraceAux]
    by_cases heq1 : sqCellExit p = e.pane1
    · have hglQ : sqPaneEdge (sqCellExit p) ∈ Q.glued := by
        rw [heq1, sqPaneEdge_pane1]; exact List.mem_cons_self
      simp only [hglQ, ↓reduceIte]
      rw [heq1, sqEdge_pane1_opp]
      simp only [↓reduceIte]
      have hngl2 : sqPaneEdge (P.sqRay e.pane2) ∉ P.glued :=
        ((mem_bdryPanes_iff P _).mp (P.sqRay_maps_to hb₂)).2
      have hne2 : sqPaneEdge (P.sqRay e.pane2) ≠ e := fun h => by
        rcases (sqPaneEdge_eq_iff _ e).mp h with h' | h'
        · exact hno2.2 h'
        · exact hno2.1 h'
      have hs := hsame_stop P.cells.length f e.pane2 0 hngl2 hne2 hf
      rw [hshift f e.pane2 (k + 1) 0, hs]; rfl
    · by_cases heq2 : sqCellExit p = e.pane2
      · have hglQ : sqPaneEdge (sqCellExit p) ∈ Q.glued := by
          rw [heq2, sqPaneEdge_pane2]; exact List.mem_cons_self
        have h2ne1 : e.pane2 ≠ e.pane1 := by
          rw [← sqEdge_pane2_opp]; exact (sqOppPane_ne e.pane2).symm
        simp only [hglQ, ↓reduceIte]
        rw [heq2, sqEdge_pane2_opp]
        simp only [h2ne1, ↓reduceIte]
        have hngl1 : sqPaneEdge (P.sqRay e.pane1) ∉ P.glued :=
          ((mem_bdryPanes_iff P _).mp (P.sqRay_maps_to hb₁)).2
        have hne1 : sqPaneEdge (P.sqRay e.pane1) ≠ e := fun h => by
          rcases (sqPaneEdge_eq_iff _ e).mp h with h' | h'
          · exact hno1.1 h'
          · exact hno1.2 h'
        have hs := hsame_stop P.cells.length f e.pane1 0 hngl1 hne1 hf
        rw [hshift f e.pane1 (k + 1) 0, hs]; rfl
      · have hne : sqPaneEdge (sqCellExit p) ≠ e := fun h => by
          rcases (sqPaneEdge_eq_iff _ e).mp h with h' | h'
          · exact heq1 h'
          · exact heq2 h'
        have hnotQ : sqPaneEdge (sqCellExit p) ∉ Q.glued := by
          simp [Q, glueEdge, hngl, hne]
        simp [hnotQ, heq1, heq2]
  have hcross : ∀ (f₁ : Nat) (p : SqPane) (k : Nat),
      sqPaneEdge (sqRayTraceAux P f₁ p k).1 ∉ P.glued →
      (sqRayTraceAux Q (f₁ + P.cells.length + 1) p k).1 =
        if (sqRayTraceAux P f₁ p k).1 = e.pane1 then P.sqRay e.pane2
        else if (sqRayTraceAux P f₁ p k).1 = e.pane2 then P.sqRay e.pane1
        else (sqRayTraceAux P f₁ p k).1 := by
    intro f₁
    induction f₁ with
    | zero =>
      intro p k hngl
      simp only [sqRayTraceAux, Nat.zero_add] at hngl ⊢
      exact hstop_case P.cells.length p k (Nat.le_refl _) hngl
    | succ f₁ ih =>
      intro p k hngl
      have hfuel : f₁ + 1 + P.cells.length + 1 = (f₁ + P.cells.length + 1) + 1 := by omega
      rw [hfuel]
      by_cases hgl : sqPaneEdge (sqCellExit p) ∈ P.glued
      · have hglQ : sqPaneEdge (sqCellExit p) ∈ Q.glued := List.mem_cons_of_mem e hgl
        simp only [sqRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
        simp only [hglQ, ↓reduceIte]
        exact ih (sqOppPane (sqCellExit p)) (k + 1) hngl
      · simp only [sqRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
        exact hstop_case (f₁ + P.cells.length + 1) p k (by omega) hgl
  intro p hpQ
  have hpP : p ∈ P.bdryPanes := by
    rw [mem_bdryPanes_iff] at hpQ ⊢
    exact ⟨hpQ.1, fun h => hpQ.2 (List.mem_cons_of_mem e h)⟩
  have hnglQ : sqPaneEdge (Q.sqRay p) ∉ Q.glued :=
    ((mem_bdryPanes_iff Q _).mp (Q.sqRay_maps_to hpQ)).2
  have hnglP : sqPaneEdge (P.sqRay p) ∉ P.glued :=
    ((mem_bdryPanes_iff P _).mp (P.sqRay_maps_to hpP)).2
  have hirrel := sqRayTraceAux_fuel_irrel Q P.cells.length (P.cells.length + P.cells.length + 1) p 0 hnglQ (by omega)
  change (sqRayTraceAux Q P.cells.length p 0).1 = _
  rw [← hirrel]
  exact hcross P.cells.length p 0 hnglP

/-- **Lemma 1 for Square-Grid Assemblies ($\mathcal{G}_4$):**
    Gluing a single internal edge `e` into `P` changes `cycleCount` by exact `±1`:
    `-1` if `e.pane1, e.pane2` lie in distinct cycles, `+1` if in the same cycle. -/
theorem cycleCount_glueEdge_eq_gluePerm (P : SqAssembly) (e : SqEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) :
    have hb₁ : e.pane1 ∈ P.billiardPerm.dom :=
      (mem_bdryPanes_iff P _).mpr ⟨h1, by rw [sqPaneEdge_pane1]; exact he⟩
    have hb₂ : e.pane2 ∈ P.billiardPerm.dom :=
      (mem_bdryPanes_iff P _).mpr ⟨h2, by rw [sqPaneEdge_pane2]; exact he⟩
    have hne : e.pane1 ≠ e.pane2 := by
      rw [← sqEdge_pane1_opp]; exact (sqOppPane_ne e.pane1).symm
    have hno1 : P.billiardPerm.f e.pane1 ≠ e.pane1 ∧ P.billiardPerm.f e.pane1 ≠ e.pane2 := by
      have h := P.sq_no_interior_loop hb₁; rw [sqEdge_pane1_opp] at h; exact h
    have hno2 : P.billiardPerm.f e.pane2 ≠ e.pane2 ∧ P.billiardPerm.f e.pane2 ≠ e.pane1 := by
      have h := P.sq_no_interior_loop hb₂; rw [sqEdge_pane2_opp] at h; exact h
    (P.glueEdge e he h1 h2).cycleCount =
      FinPerm.cycleCount (FinPerm.gluePerm P.billiardPerm e.pane1 e.pane2
        hb₁ hb₂ hne hno1.2 hno2.2 hno1.1 hno2.1) := by
  intro hb₁ hb₂ hne hno1 hno2
  apply FinPerm.cycleCount_eq_of_ext
  · intro x
    simp only [billiardPerm, FinPerm.ofLeftInv, FinPerm.gluePerm, List.mem_filter,
      decide_eq_true_iff, mem_bdryPanes_iff]
    constructor
    · rintro ⟨hxcell, hngl⟩
      have hxne1 : x ≠ e.pane1 := fun h => hngl (by rw [h, sqPaneEdge_pane1]; exact List.mem_cons_self)
      have hxne2 : x ≠ e.pane2 := fun h => hngl (by rw [h, sqPaneEdge_pane2]; exact List.mem_cons_self)
      exact ⟨⟨hxcell, fun h => hngl (List.mem_cons_of_mem e h)⟩, hxne1, hxne2⟩
    · rintro ⟨⟨hxcell, hnglP⟩, hxne1, hxne2⟩
      refine ⟨hxcell, ?_⟩
      intro hmem
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · rcases (sqPaneEdge_eq_iff x e).mp hEq with h | h
        · exact hxne1 h
        · exact hxne2 h
      · exact hnglP hmem'
  · intro x hx
    simp only [billiardPerm, FinPerm.ofLeftInv, FinPerm.gluePerm] at hx ⊢
    exact sqRay_glueEdge P e he h1 h2 x hx

theorem cycleCount_glueEdge_pm_one (P : SqAssembly) (e : SqEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) :
    (P.glueEdge e he h1 h2).cycleCount + 1 = P.cycleCount ∨
    (P.glueEdge e he h1 h2).cycleCount = P.cycleCount + 1 := by
  rw [cycleCount_glueEdge_eq_gluePerm P e he h1 h2]
  exact FinPerm.cycleCount_glue_pm_one _ _ _ _ _ _ _ _ _ _

theorem cycleCount_glueEdge_diff (P : SqAssembly) (e : SqEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells)
    (hdiff : ¬ FinPerm.SameCycle P.billiardPerm e.pane1 e.pane2) :
    (P.glueEdge e he h1 h2).cycleCount + 1 = P.cycleCount := by
  rw [cycleCount_glueEdge_eq_gluePerm P e he h1 h2]
  exact FinPerm.cycleCount_glue_diff _ _ _ _ _ _ _ _ _ _ hdiff

theorem cycleCount_glueEdge_same (P : SqAssembly) (e : SqEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells)
    (hsame : FinPerm.SameCycle P.billiardPerm e.pane1 e.pane2) :
    (P.glueEdge e he h1 h2).cycleCount = P.cycleCount + 1 := by
  rw [cycleCount_glueEdge_eq_gluePerm P e he h1 h2]
  exact FinPerm.cycleCount_glue_same _ _ _ _ _ _ _ _ _ _ hsame

end SqAssembly

/-! ## Section 3: Triangular-Grid Billiard Assemblies ($\mathcal{G}_3$) -/

/-- A unit equilateral triangle cell `(i, j, isDown)`:
    - `isDown = false`: upward triangle `△` with vertices `(i,j), (i+1,j), (i,j+1)`.
    - `isDown = true`: downward triangle `▽` with vertices `(i+1,j+1), (i,j+1), (i+1,j)`. -/
abbrev TriCell := Int × Int × Bool

/-- The 3 edges of a unit triangle (`0, 1, 2`). -/
abbrev TriSide := Fin 3

/-- A directed pane `(cell, side)` on a unit triangle. -/
abbrev TriPane := TriCell × TriSide

/-- Canonical representation of an undirected triangular-grid edge, indexed by its unique
    incident UP triangle `(i, j, false)` and side `d ∈ Fin 3`. -/
structure TriEdge where
  i : Int
  j : Int
  side : TriSide
  deriving DecidableEq, Repr

def TriEdge.pane1 (e : TriEdge) : TriPane :=
  ((e.i, e.j, false), e.side)

def TriEdge.pane2 (e : TriEdge) : TriPane :=
  match e.side.val with
  | 0 => ((e.i, e.j - 1, true), 0)
  | 1 => ((e.i, e.j, true), 1)
  | _ => ((e.i - 1, e.j, true), 2)

def triPaneEdge (p : TriPane) : TriEdge :=
  if p.1.2.2 = false then
    ⟨p.1.1, p.1.2.1, p.2⟩
  else
    match p.2.val with
    | 0 => ⟨p.1.1, p.1.2.1 + 1, 0⟩
    | 1 => ⟨p.1.1, p.1.2.1, 1⟩
    | _ => ⟨p.1.1 + 1, p.1.2.1, 2⟩

def triOppPane (p : TriPane) : TriPane :=
  if p.1.2.2 = false then
    match p.2.val with
    | 0 => ((p.1.1, p.1.2.1 - 1, true), 0)
    | 1 => ((p.1.1, p.1.2.1, true), 1)
    | _ => ((p.1.1 - 1, p.1.2.1, true), 2)
  else
    match p.2.val with
    | 0 => ((p.1.1, p.1.2.1 + 1, false), 0)
    | 1 => ((p.1.1, p.1.2.1, false), 1)
    | _ => ((p.1.1 + 1, p.1.2.1, false), 2)

theorem triOppPane_invol (p : TriPane) : triOppPane (triOppPane p) = p := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;> (match d, hd with | 0, _ => simp [triOppPane] | 1, _ => simp [triOppPane] | 2, _ => simp [triOppPane])

theorem triPaneEdge_opp (p : TriPane) : triPaneEdge (triOppPane p) = triPaneEdge p := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;> (match d, hd with | 0, _ => simp [triOppPane, triPaneEdge] | 1, _ => simp [triOppPane, triPaneEdge] | 2, _ => simp [triOppPane, triPaneEdge])

theorem triOppPane_ne (p : TriPane) : triOppPane p ≠ p := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;> (match d, hd with | 0, _ => simp [triOppPane] | 1, _ => simp [triOppPane] | 2, _ => simp [triOppPane])

theorem triEdge_pane1_opp (e : TriEdge) : triOppPane e.pane1 = e.pane2 := by
  rcases e with ⟨i, j, ⟨d, hd⟩⟩
  match d, hd with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem triEdge_pane2_opp (e : TriEdge) : triOppPane e.pane2 = e.pane1 := by
  rw [← triEdge_pane1_opp, triOppPane_invol]

theorem triPaneEdge_pane1 (e : TriEdge) : triPaneEdge e.pane1 = e := by
  rcases e with ⟨i, j, ⟨d, hd⟩⟩
  match d, hd with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem triPaneEdge_pane2 (e : TriEdge) : triPaneEdge e.pane2 = e := by
  rw [← triEdge_pane1_opp, triPaneEdge_opp, triPaneEdge_pane1]

theorem triPaneEdge_eq_iff (p : TriPane) (e : TriEdge) :
    triPaneEdge p = e ↔ p = e.pane1 ∨ p = e.pane2 := by
  constructor
  · intro h; subst h
    rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
    cases t
    · exact Or.inl rfl
    · match d, hd with
      | 0, _ => exact Or.inr (by simp [triPaneEdge, TriEdge.pane2])
      | 1, _ => exact Or.inr (by simp [triPaneEdge, TriEdge.pane2])
      | 2, _ => exact Or.inr (by simp [triPaneEdge, TriEdge.pane2])
  · rintro (rfl | rfl)
    · exact triPaneEdge_pane1 e
    · exact triPaneEdge_pane2 e

/-- $60^\circ$ plabic rules of the road inside a unit triangle:
    - UP (`false`): turn right `(d + 1) % 3`.
    - DOWN (`true`): turn left `(d + 2) % 3`. -/
def triCellExit (p : TriPane) : TriPane :=
  if p.1.2.2 = false then
    (p.1, ⟨(p.2.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)
  else
    (p.1, ⟨(p.2.val + 2) % 3, Nat.mod_lt _ (by omega)⟩)

def triCellEnter (p : TriPane) : TriPane :=
  if p.1.2.2 = false then
    (p.1, ⟨(p.2.val + 2) % 3, Nat.mod_lt _ (by omega)⟩)
  else
    (p.1, ⟨(p.2.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)

theorem triCellEnter_exit (p : TriPane) : triCellEnter (triCellExit p) = p := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;> (simp only [triCellEnter, triCellExit, ↓reduceIte, Bool.true_eq_false, Prod.mk.injEq, Fin.ext_iff, true_and]; omega)

/-- Twice the midpoint coordinates of a triangular-grid pane in `ℤ²` (lattice basis). -/
def triMid2 (p : TriPane) : Int × Int :=
  if p.1.2.2 = false then
    match p.2.val with
    | 0 => (2 * p.1.1 + 1, 2 * p.1.2.1)
    | 1 => (2 * p.1.1 + 1, 2 * p.1.2.1 + 1)
    | _ => (2 * p.1.1, 2 * p.1.2.1 + 1)
  else
    match p.2.val with
    | 0 => (2 * p.1.1 + 1, 2 * p.1.2.1 + 2)
    | 1 => (2 * p.1.1 + 1, 2 * p.1.2.1 + 1)
    | _ => (2 * p.1.1 + 2, 2 * p.1.2.1 + 1)

/-- The 3 ray directions in $\mathcal{G}_3$: `0 = (0, 1)` (60°), `1 = (-1, 0)` (180°), `2 = (1, -1)` (300°). -/
def triDirVec : Fin 3 → Int × Int
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (-1, 0)
  | ⟨2, _⟩ => (1, -1)

/-- Ray direction index `∈ Fin 3` when entering cell `p.1` from pane `p.2`. -/
def triEnterDir (p : TriPane) : Fin 3 :=
  if p.1.2.2 = false then
    p.2
  else
    ⟨(p.2.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

/-- `6 * centroid` of a triangular cell in `ℤ²`. -/
def triCellKey (c : TriCell) : Int × Int :=
  if c.2.2 = false then (6 * c.1 + 2, 6 * c.2.1 + 2)
  else (6 * c.1 + 4, 6 * c.2.1 + 4)

theorem triMid2_opp (p : TriPane) : triMid2 (triOppPane p) = triMid2 p := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;>
    (match d, hd with
     | 0, _ => simp [triOppPane, triMid2]; omega
     | 1, _ => simp [triOppPane, triMid2]
     | 2, _ => simp [triOppPane, triMid2]; omega)

theorem triMid2_exit (p : TriPane) :
    (triMid2 (triCellExit p)).1 = (triMid2 p).1 + (triDirVec (triEnterDir p)).1 ∧
    (triMid2 (triCellExit p)).2 = (triMid2 p).2 + (triDirVec (triEnterDir p)).2 := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;>
    (match d, hd with
     | 0, _ => simp [triCellExit, triEnterDir, triMid2, triDirVec]; try omega
     | 1, _ => simp [triCellExit, triEnterDir, triMid2, triDirVec]; try omega
     | 2, _ => simp [triCellExit, triEnterDir, triMid2, triDirVec]; try omega)

theorem triEnterDir_cross (p : TriPane) :
    triEnterDir (triOppPane (triCellExit p)) = triEnterDir p := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;> (match d, hd with | 0, _ => simp [triEnterDir, triOppPane, triCellExit] | 1, _ => simp [triEnterDir, triOppPane, triCellExit] | 2, _ => simp [triEnterDir, triOppPane, triCellExit])

private theorem triDot_cell_gt_mid (p : TriPane) :
    (triDirVec (triEnterDir p)).1 * (3 * (triMid2 p).1) +
    (triDirVec (triEnterDir p)).2 * (3 * (triMid2 p).2) <
    (triDirVec (triEnterDir p)).1 * (triCellKey p.1).1 +
    (triDirVec (triEnterDir p)).2 * (triCellKey p.1).2 := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;>
    (match d, hd with
     | 0, _ => simp [triDirVec, triEnterDir, triMid2, triCellKey]; omega
     | 1, _ => simp [triDirVec, triEnterDir, triMid2, triCellKey]; omega
     | 2, _ => simp [triDirVec, triEnterDir, triMid2, triCellKey]; omega)

private theorem triDot_cell_lt_exit (p : TriPane) :
    (triDirVec (triEnterDir p)).1 * (triCellKey p.1).1 +
    (triDirVec (triEnterDir p)).2 * (triCellKey p.1).2 <
    (triDirVec (triEnterDir p)).1 * (3 * (triMid2 (triCellExit p)).1) +
    (triDirVec (triEnterDir p)).2 * (3 * (triMid2 (triCellExit p)).2) := by
  rcases p with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
  cases t <;>
    (match d, hd with
     | 0, _ => simp [triDirVec, triEnterDir, triMid2, triCellExit, triCellKey]; omega
     | 1, _ => simp [triDirVec, triEnterDir, triMid2, triCellExit, triCellKey]; omega
     | 2, _ => simp [triDirVec, triEnterDir, triMid2, triCellExit, triCellKey]; omega)

private theorem triDot_mid_inc (p : TriPane) :
    (triDirVec (triEnterDir p)).1 * (3 * (triMid2 p).1) +
    (triDirVec (triEnterDir p)).2 * (3 * (triMid2 p).2) <
    (triDirVec (triEnterDir p)).1 * (3 * (triMid2 (triCellExit p)).1) +
    (triDirVec (triEnterDir p)).2 * (3 * (triMid2 (triCellExit p)).2) := by
  have h1 := triDot_cell_gt_mid p
  have h2 := triDot_cell_lt_exit p
  omega

/-- A finite triangular-grid billiard assembly ($\mathcal{G}_3$). -/
structure TriAssembly where
  cells : List TriCell
  cells_nodup : cells.Nodup
  glued : List TriEdge
  glued_nodup : glued.Nodup
  glued_valid : ∀ e ∈ glued, e.pane1.1 ∈ cells ∧ e.pane2.1 ∈ cells

namespace TriAssembly

def allPanes (P : TriAssembly) : List TriPane :=
  P.cells.flatMap (fun c => [(c, 0), (c, 1), (c, 2)])

def bdryPanes (P : TriAssembly) : List TriPane :=
  P.allPanes.filter (fun p => decide (triPaneEdge p ∉ P.glued))

def area (P : TriAssembly) : Nat := P.cells.length
def internal (P : TriAssembly) : Nat := P.glued.length
def perim (P : TriAssembly) : Nat := P.bdryPanes.length

theorem allPanes_nodup (P : TriAssembly) : P.allPanes.Nodup := by
  unfold allPanes
  have haux : ∀ (cs : List TriCell), cs.Nodup →
      (cs.flatMap (fun c => ([(c, (0 : Fin 3)), (c, 1), (c, 2)] : List TriPane))).Nodup := by
    intro cs
    induction cs with
    | nil => intro _; exact List.nodup_nil
    | cons c rest ih =>
      intro hnd
      obtain ⟨hc, hrest⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      rw [List.nodup_append]
      refine ⟨by simp, ih hrest, ?_⟩
      intro a ha b hb heq
      subst heq
      obtain ⟨c', hc', hb'⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb'
      rcases ha with rfl | rfl | rfl <;>
        (rcases hb' with h | h | h <;> cases h <;> exact hc hc')
  exact haux P.cells P.cells_nodup

theorem bdryPanes_nodup (P : TriAssembly) : P.bdryPanes.Nodup :=
  P.allPanes_nodup.filter _

theorem mem_allPanes_iff (P : TriAssembly) (p : TriPane) :
    p ∈ P.allPanes ↔ p.1 ∈ P.cells := by
  unfold allPanes
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact hc
  · intro hc
    refine ⟨p.1, hc, ?_⟩
    rcases p with ⟨c, ⟨d, hd⟩⟩
    match d, hd with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp

theorem mem_bdryPanes_iff (P : TriAssembly) (p : TriPane) :
    p ∈ P.bdryPanes ↔ p.1 ∈ P.cells ∧ triPaneEdge p ∉ P.glued := by
  unfold bdryPanes
  rw [List.mem_filter, mem_allPanes_iff, decide_eq_true_iff]

/-- Exact Euler/incidence perimeter identity in $\mathcal{G}_3$: `3 * A = 2 * I + L`. -/
theorem three_area_eq_two_internal_add_perim (P : TriAssembly) :
    3 * P.area = 2 * P.internal + P.perim := by
  have hall_len : P.allPanes.length = 3 * P.area := by
    unfold allPanes area
    induction P.cells with
    | nil => rfl
    | cons _ rest ih => simp [List.flatMap_cons, ih]; omega
  have hpart : P.allPanes.length =
      (P.allPanes.filter (fun p => decide (triPaneEdge p ∈ P.glued))).length +
      P.bdryPanes.length := by
    unfold bdryPanes
    have haux : ∀ (l : List TriPane) (f : TriPane → Bool),
        l.length = (l.filter f).length + (l.filter (fun x => !f x)).length := by
      intro l f
      induction l with
      | nil => rfl
      | cons a t ih => cases h : f a <;> simp [h] <;> omega
    have h := haux P.allPanes (fun p => decide (triPaneEdge p ∈ P.glued))
    simpa [Bool.not_eq_true'] using h
  let gluedPanes := P.glued.flatMap (fun e => [e.pane1, e.pane2])
  have hgp_len : gluedPanes.length = 2 * P.internal := by
    unfold gluedPanes internal
    induction P.glued with
    | nil => rfl
    | cons _ rest ih => simp [List.flatMap_cons, ih]; omega
  have hgp_nd : gluedPanes.Nodup := by
    unfold gluedPanes
    have haux : ∀ (es : List TriEdge), es.Nodup →
        (es.flatMap (fun e => [e.pane1, e.pane2])).Nodup := by
      intro es
      induction es with
      | nil => intro _; exact List.nodup_nil
      | cons e rest ih =>
        intro hnd
        obtain ⟨he, hrest⟩ := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons]
        rw [List.nodup_append]
        have h12 : e.pane1 ≠ e.pane2 := by
          rw [← triEdge_pane1_opp]; exact (triOppPane_ne e.pane1).symm
        refine ⟨by simp [h12], ih hrest, ?_⟩
        intro a ha b hb hab
        subst hab
        obtain ⟨e', he', ha'⟩ := List.mem_flatMap.mp hb
        have heq_e : triPaneEdge a = e := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact triPaneEdge_pane1 e
          · exact triPaneEdge_pane2 e
        have heq_e' : triPaneEdge a = e' := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with rfl | rfl
          · exact triPaneEdge_pane1 e'
          · exact triPaneEdge_pane2 e'
        rw [heq_e] at heq_e'
        exact he (heq_e' ▸ he')
    exact haux P.glued P.glued_nodup
  have hgp_mem : ∀ p, p ∈ gluedPanes ↔ p ∈ P.allPanes.filter (fun q => decide (triPaneEdge q ∈ P.glued)) := by
    intro p
    rw [List.mem_filter, mem_allPanes_iff, decide_eq_true_iff]
    unfold gluedPanes
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨e, he, hp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨h1, h2⟩ := P.glued_valid e he
      rcases hp with rfl | rfl
      · exact ⟨h1, by rw [triPaneEdge_pane1]; exact he⟩
      · exact ⟨h2, by rw [triPaneEdge_pane2]; exact he⟩
    · rintro ⟨_, hmem⟩
      refine ⟨triPaneEdge p, hmem, ?_⟩
      rcases (triPaneEdge_eq_iff p (triPaneEdge p)).mp rfl with h | h
      · exact List.mem_cons_self |> fun h' => h ▸ h'
      · exact List.mem_cons_of_mem _ (h ▸ List.mem_cons_self)
  have heq_len : (P.allPanes.filter (fun p => decide (triPaneEdge p ∈ P.glued))).length = gluedPanes.length := by
    have hle1 := length_le_of_inj_map _ _ (P.allPanes_nodup.filter _) id
      (fun x hx => (hgp_mem x).mpr hx) (fun _ _ _ _ h => h)
    have hle2 := length_le_of_inj_map _ _ hgp_nd id
      (fun x hx => (hgp_mem x).mp hx) (fun _ _ _ _ h => h)
    omega
  unfold perim
  omega

def triRayTraceAux (P : TriAssembly) : Nat → TriPane → Nat → TriPane × Nat
  | 0, p, k => (triCellExit p, k + 1)
  | fuel + 1, p, k =>
    let q := triCellExit p
    if triPaneEdge q ∈ P.glued then
      triRayTraceAux P fuel (triOppPane q) (k + 1)
    else
      (q, k + 1)

def triRayTraceInvAux (P : TriAssembly) : Nat → TriPane → TriPane
  | 0, q => triCellEnter q
  | fuel + 1, q =>
    let p := triCellEnter q
    if triPaneEdge p ∈ P.glued then
      triRayTraceInvAux P fuel (triOppPane p)
    else
      p

def triRay (P : TriAssembly) (p : TriPane) : TriPane :=
  (triRayTraceAux P P.cells.length p 0).1

def triRaySteps (P : TriAssembly) (p : TriPane) : Nat :=
  (triRayTraceAux P P.cells.length p 0).2

def triRayInv (P : TriAssembly) (q : TriPane) : TriPane :=
  triRayTraceInvAux P P.cells.length q

theorem triRayTraceAux_mid2 (P : TriAssembly) :
    ∀ (fuel : Nat) (p : TriPane) (k : Nat),
      let res := triRayTraceAux P fuel p k
      res.2 ≥ k + 1 ∧
      (triMid2 res.1).1 = (triMid2 p).1 + ((res.2 - k : Nat) : Int) * (triDirVec (triEnterDir p)).1 ∧
      (triMid2 res.1).2 = (triMid2 p).2 + ((res.2 - k : Nat) : Int) * (triDirVec (triEnterDir p)).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro p k
    simp only [triRayTraceAux]
    obtain ⟨h1, h2⟩ := triMid2_exit p
    have hsub : k + 1 - k = 1 := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub]; simp [h1]
    · rw [hsub]; simp [h2]
  | succ fuel ih =>
    intro p k
    simp only [triRayTraceAux]
    split
    · have hih := ih (triOppPane (triCellExit p)) (k + 1)
      have hdir := triEnterDir_cross p
      have hmid_opp := triMid2_opp (triCellExit p)
      obtain ⟨h1, h2⟩ := triMid2_exit p
      have hge := hih.1
      have hsub : ((triRayTraceAux P fuel (triOppPane (triCellExit p)) (k + 1)).2 - k : Nat) =
          ((triRayTraceAux P fuel (triOppPane (triCellExit p)) (k + 1)).2 - (k + 1) : Nat) + 1 := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [hih.2.1, hmid_opp, h1, hdir, hsub]
        have hm : (((triRayTraceAux P fuel (triOppPane (triCellExit p)) (k + 1)).2 - (k + 1) + 1 : Nat) : Int) *
            (triDirVec (triEnterDir p)).1 =
            (((triRayTraceAux P fuel (triOppPane (triCellExit p)) (k + 1)).2 - (k + 1) : Nat) : Int) *
            (triDirVec (triEnterDir p)).1 + (triDirVec (triEnterDir p)).1 := by
          rw [Int.natCast_add, Int.add_mul]; simp
        omega
      · rw [hih.2.2, hmid_opp, h2, hdir, hsub]
        have hm : (((triRayTraceAux P fuel (triOppPane (triCellExit p)) (k + 1)).2 - (k + 1) + 1 : Nat) : Int) *
            (triDirVec (triEnterDir p)).2 =
            (((triRayTraceAux P fuel (triOppPane (triCellExit p)) (k + 1)).2 - (k + 1) : Nat) : Int) *
            (triDirVec (triEnterDir p)).2 + (triDirVec (triEnterDir p)).2 := by
          rw [Int.natCast_add, Int.add_mul]; simp
        omega
    · obtain ⟨h1, h2⟩ := triMid2_exit p
      have hsub : k + 1 - k = 1 := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [hsub]; simp [h1]
      · rw [hsub]; simp [h2]

private theorem triRayTraceAux_terminates (P : TriAssembly) :
    ∀ (fuel : Nat) (p : TriPane) (k : Nat) (visited : List TriCell),
      p.1 ∈ P.cells →
      (∀ c ∈ visited, c ∈ P.cells) →
      visited.Nodup →
      (∀ c ∈ visited, (triDirVec (triEnterDir p)).1 * (triCellKey c).1 +
                        (triDirVec (triEnterDir p)).2 * (triCellKey c).2 <
                        (triDirVec (triEnterDir p)).1 * (3 * (triMid2 p).1) +
                        (triDirVec (triEnterDir p)).2 * (3 * (triMid2 p).2)) →
      P.cells.length - visited.length ≤ fuel →
      (triRayTraceAux P fuel p k).1 ∈ P.bdryPanes ∧
      (triRayTraceAux P fuel p k).2 - k ≤ P.cells.length - visited.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro p k visited hp hsub hnd hlt hfuel
    exfalso
    have hp_not_vis : p.1 ∉ visited := fun hmem =>
      Int.lt_asymm (hlt p.1 hmem) (triDot_cell_gt_mid p)
    have hle := length_le_of_inj_map (p.1 :: visited) P.cells
      (List.nodup_cons.mpr ⟨hp_not_vis, hnd⟩) id
      (fun c hc => by
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hp
        · exact hsub c hc')
      (fun _ _ _ _ h => h)
    simp at hle; omega
  | succ fuel ih =>
    intro p k visited hp hsub hnd hlt hfuel
    have hp_not_vis : p.1 ∉ visited := fun hmem =>
      Int.lt_asymm (hlt p.1 hmem) (triDot_cell_gt_mid p)
    have hvis_lt : visited.length < P.cells.length := by
      have hle := length_le_of_inj_map (p.1 :: visited) P.cells
        (List.nodup_cons.mpr ⟨hp_not_vis, hnd⟩) id
        (fun c hc => by
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hp
          · exact hsub c hc')
        (fun _ _ _ _ h => h)
      simp at hle; omega
    simp only [triRayTraceAux]
    split
    · rename_i hgl
      let q := triCellExit p
      let p' := triOppPane q
      have hp'_cell : p'.1 ∈ P.cells := by
        obtain ⟨h1, h2⟩ := P.glued_valid (triPaneEdge q) hgl
        change (triOppPane q).1 ∈ P.cells
        rcases q with ⟨⟨i, j, t⟩, ⟨d, hd⟩⟩
        cases t
        · match d, hd with
          | 0, _ => exact h2
          | 1, _ => exact h2
          | 2, _ => exact h2
        · match d, hd with
          | 0, _ => exact h1
          | 1, _ => exact h1
          | 2, _ => exact h1
      have hih := ih p' (k + 1) (p.1 :: visited) hp'_cell
        (fun c hc => by
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hp
          · exact hsub c hc')
        (List.nodup_cons.mpr ⟨hp_not_vis, hnd⟩)
        (fun c hc => by
          have hdir : triEnterDir p' = triEnterDir p := triEnterDir_cross p
          rw [hdir]
          have hmid_eq : triMid2 p' = triMid2 q := triMid2_opp q
          rw [hmid_eq]
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact triDot_cell_lt_exit p
          · have h1 := hlt c hc'
            have h2 := triDot_mid_inc p
            dsimp only [q]
            omega)
        (by simp; omega)
      have hge := (triRayTraceAux_mid2 P fuel p' (k + 1)).1
      refine ⟨hih.1, ?_⟩
      have hlen_le : (P.triRayTraceAux fuel p' (k + 1)).2 - (k + 1) ≤ P.cells.length - (visited.length + 1) := by
        simpa using hih.2
      change (P.triRayTraceAux fuel p' (k + 1)).2 - k ≤ P.cells.length - visited.length
      omega
    · rename_i hngl
      refine ⟨?_, by omega⟩
      rw [mem_bdryPanes_iff]
      have hcell : (triCellExit p).1 = p.1 := by
        unfold triCellExit; cases p.1.2.2 <;> rfl
      exact ⟨hcell ▸ hp, hngl⟩

theorem triRay_maps_to (P : TriAssembly) {p : TriPane} (hp : p ∈ P.bdryPanes) :
    P.triRay p ∈ P.bdryPanes :=
  (triRayTraceAux_terminates P P.cells.length p 0 []
    ((mem_bdryPanes_iff P p).mp hp).1
    (fun _ h => by simp at h) List.nodup_nil (fun _ h => by simp at h) (by simp)).1

theorem triRay_steps_le (P : TriAssembly) {p : TriPane} (hp : p ∈ P.bdryPanes) :
    1 ≤ P.triRaySteps p ∧ P.triRaySteps p ≤ P.cells.length := by
  have h1 := (triRayTraceAux_mid2 P P.cells.length p 0).1
  have h2 := (triRayTraceAux_terminates P P.cells.length p 0 []
    ((mem_bdryPanes_iff P p).mp hp).1
    (fun _ h => by simp at h) List.nodup_nil (fun _ h => by simp at h) (by simp)).2
  unfold triRaySteps
  simp at h2
  omega

theorem triRay_mid2 (P : TriAssembly) (p : TriPane) :
    (triMid2 (P.triRay p)).1 = (triMid2 p).1 + (P.triRaySteps p : Int) * (triDirVec (triEnterDir p)).1 ∧
    (triMid2 (P.triRay p)).2 = (triMid2 p).2 + (P.triRaySteps p : Int) * (triDirVec (triEnterDir p)).2 := by
  have h := triRayTraceAux_mid2 P P.cells.length p 0
  unfold triRay triRaySteps
  simpa using h.2

/-- **No-Interior-Loop Property ($\mathcal{G}_3$):**
    1. No ray exits at its own starting pane (`triRay P p ≠ p`).
    2. No ray exits at the opposite pane of the same grid segment (`triRay P p ≠ triOppPane p`). -/
theorem tri_no_interior_loop (P : TriAssembly) {p : TriPane} (hp : p ∈ P.bdryPanes) :
    P.triRay p ≠ p ∧ P.triRay p ≠ triOppPane p := by
  obtain ⟨h1, h2⟩ := triRay_mid2 P p
  have hpos := (triRay_steps_le P hp).1
  have hne_mid : triMid2 (P.triRay p) ≠ triMid2 p := by
    intro heq
    have hx : (triMid2 (P.triRay p)).1 = (triMid2 p).1 := congrArg Prod.fst heq
    have hy : (triMid2 (P.triRay p)).2 = (triMid2 p).2 := congrArg Prod.snd heq
    rw [h1] at hx; rw [h2] at hy
    cases hdir : triEnterDir p with
    | mk d hd =>
      rw [hdir] at hx hy
      match d, hd with
      | 0, _ => simp [triDirVec] at hy; omega
      | 1, _ => simp [triDirVec] at hx; omega
      | 2, _ => simp [triDirVec] at hx; omega
  exact ⟨fun h => hne_mid (congrArg triMid2 h),
         fun h => hne_mid ((congrArg triMid2 h).trans (triMid2_opp p))⟩

private theorem triRayTraceInvAux_of_fwd (P : TriAssembly) :
    ∀ (f₁ : Nat) (p : TriPane) (k : Nat) (d : Nat),
      triRayTraceInvAux P (((triRayTraceAux P f₁ p k).2 - k) + d) (triRayTraceAux P f₁ p k).1 =
        if triPaneEdge p ∈ P.glued then triRayTraceInvAux P d (triOppPane p) else p := by
  intro f₁
  induction f₁ with
  | zero =>
    intro p k d
    simp only [triRayTraceAux]
    have hsub : k + 1 - k + d = d + 1 := by omega
    rw [hsub]
    simp [triRayTraceInvAux, triCellEnter_exit]
  | succ f₁ ih =>
    intro p k d
    simp only [triRayTraceAux]
    split
    · rename_i hgl
      let p' := triOppPane (triCellExit p)
      have hge := (triRayTraceAux_mid2 P f₁ p' (k + 1)).1
      have hsub : (triRayTraceAux P f₁ p' (k + 1)).2 - k + d =
          ((triRayTraceAux P f₁ p' (k + 1)).2 - (k + 1)) + (d + 1) := by omega
      rw [hsub, ih p' (k + 1) (d + 1)]
      have hgl' : triPaneEdge p' ∈ P.glued := by
        simpa [p', triPaneEdge_opp] using hgl
      simp only [hgl', ↓reduceIte, p', triOppPane_invol]
      simp [triRayTraceInvAux, triCellEnter_exit]
    · have hsub : k + 1 - k + d = d + 1 := by omega
      rw [hsub]
      simp [triRayTraceInvAux, triCellEnter_exit]

theorem triRay_left_inv (P : TriAssembly) {p : TriPane} (hp : p ∈ P.bdryPanes) :
    P.triRayInv (P.triRay p) = p := by
  have hle := (triRay_steps_le P hp).2
  have hngl := ((mem_bdryPanes_iff P p).mp hp).2
  have h := triRayTraceInvAux_of_fwd P P.cells.length p 0 (P.cells.length - P.triRaySteps p)
  have hsum : (P.triRayTraceAux P.cells.length p 0).2 - 0 + (P.cells.length - P.triRaySteps p) =
      P.cells.length := by
    unfold triRaySteps at *; omega
  rw [hsum] at h
  simpa [triRayInv, triRay, hngl] using h

/-- The exact finite billiard permutation `π_P` on `∂P` for a triangular-grid assembly `P`. -/
def billiardPerm (P : TriAssembly) : FinPerm TriPane :=
  FinPerm.ofLeftInv P.bdryPanes P.bdryPanes_nodup P.triRay P.triRayInv
    (fun _ hp => P.triRay_maps_to hp) (fun _ hp => P.triRay_left_inv hp)

/-- The billiard cycle count `c(P)` of a triangular-grid assembly `P`. -/
def cycleCount (P : TriAssembly) : Nat :=
  FinPerm.cycleCount P.billiardPerm

/-- Glue a single unglued internal edge `e` into `P`. -/
def glueEdge (P : TriAssembly) (e : TriEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) : TriAssembly where
  cells := P.cells
  cells_nodup := P.cells_nodup
  glued := e :: P.glued
  glued_nodup := List.nodup_cons.mpr ⟨he, P.glued_nodup⟩
  glued_valid := fun e' he' => by
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact ⟨h1, h2⟩
    · exact P.glued_valid e' hmem

private theorem triRayTraceAux_fuel_irrel (P : TriAssembly) :
    ∀ (f₁ f₂ : Nat) (p : TriPane) (k : Nat),
      triPaneEdge (triRayTraceAux P f₁ p k).1 ∉ P.glued →
      f₁ ≤ f₂ →
      (triRayTraceAux P f₂ p k).1 = (triRayTraceAux P f₁ p k).1 := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ p k hngl _
    cases f₂ with
    | zero => rfl
    | succ f₂ => simp only [triRayTraceAux] at hngl ⊢; simp [hngl]
  | succ f₁ ih =>
    intro f₂ p k hngl hle
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [triRayTraceAux] at hngl ⊢
      split at hngl
      · rename_i hgl
        simp only [hgl, ↓reduceIte]
        exact ih f₂ (triOppPane (triCellExit p)) (k + 1) hngl (by omega)
      · rename_i hgl
        simp [hgl]

theorem triRay_glueEdge (P : TriAssembly) (e : TriEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) :
    ∀ p ∈ (P.glueEdge e he h1 h2).bdryPanes,
      (P.glueEdge e he h1 h2).triRay p =
        if P.triRay p = e.pane1 then P.triRay e.pane2
        else if P.triRay p = e.pane2 then P.triRay e.pane1
        else P.triRay p := by
  let Q := P.glueEdge e he h1 h2
  have hb₁ : e.pane1 ∈ P.bdryPanes := (mem_bdryPanes_iff P _).mpr ⟨h1, by rw [triPaneEdge_pane1]; exact he⟩
  have hb₂ : e.pane2 ∈ P.bdryPanes := (mem_bdryPanes_iff P _).mpr ⟨h2, by rw [triPaneEdge_pane2]; exact he⟩
  have hno1 := P.tri_no_interior_loop hb₁
  have hno2 := P.tri_no_interior_loop hb₂
  rw [triEdge_pane1_opp] at hno1
  rw [triEdge_pane2_opp] at hno2
  have hsame_stop : ∀ (f₁ f₂ : Nat) (p : TriPane) (k : Nat),
      triPaneEdge (triRayTraceAux P f₁ p k).1 ∉ P.glued →
      triPaneEdge (triRayTraceAux P f₁ p k).1 ≠ e →
      f₁ ≤ f₂ →
      (triRayTraceAux Q f₂ p k).1 = (triRayTraceAux P f₁ p k).1 := by
    intro f₁
    induction f₁ with
    | zero =>
      intro f₂ p k hngl hne _
      cases f₂ with
      | zero => rfl
      | succ f₂ =>
        simp only [triRayTraceAux] at hngl hne ⊢
        have hnotQ : triPaneEdge (triCellExit p) ∉ Q.glued := by simp [Q, glueEdge, hngl, hne]
        simp [hnotQ]
    | succ f₁ ih =>
      intro f₂ p k hngl hne hle
      cases f₂ with
      | zero => omega
      | succ f₂ =>
        by_cases hgl : triPaneEdge (triCellExit p) ∈ P.glued
        · have hglQ : triPaneEdge (triCellExit p) ∈ Q.glued := List.mem_cons_of_mem e hgl
          simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl hne ⊢
          simp only [hglQ, ↓reduceIte]
          exact ih f₂ (triOppPane (triCellExit p)) (k + 1) hngl hne (by omega)
        · simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl hne ⊢
          have hnotQ : triPaneEdge (triCellExit p) ∉ Q.glued := by simp [Q, glueEdge, hgl, hne]
          simp [hnotQ]
  have hshift : ∀ (f : Nat) (q : TriPane) (k₁ k₂ : Nat),
      (triRayTraceAux Q f q k₁).1 = (triRayTraceAux Q f q k₂).1 := by
    intro f
    induction f with
    | zero => intro _ _ _; rfl
    | succ f ihf =>
      intro q k₁ k₂; simp only [triRayTraceAux]
      split
      · exact ihf _ _ _
      · rfl
  have hstop_case : ∀ (f : Nat) (p : TriPane) (k : Nat),
      P.cells.length ≤ f →
      triPaneEdge (triCellExit p) ∉ P.glued →
      (triRayTraceAux Q (f + 1) p k).1 =
        if triCellExit p = e.pane1 then P.triRay e.pane2
        else if triCellExit p = e.pane2 then P.triRay e.pane1
        else triCellExit p := by
    intro f p k hf hngl
    simp only [triRayTraceAux]
    by_cases heq1 : triCellExit p = e.pane1
    · have hglQ : triPaneEdge (triCellExit p) ∈ Q.glued := by
        rw [heq1, triPaneEdge_pane1]; exact List.mem_cons_self
      simp only [hglQ, ↓reduceIte]
      rw [heq1, triEdge_pane1_opp]
      simp only [↓reduceIte]
      have hngl2 : triPaneEdge (P.triRay e.pane2) ∉ P.glued :=
        ((mem_bdryPanes_iff P _).mp (P.triRay_maps_to hb₂)).2
      have hne2 : triPaneEdge (P.triRay e.pane2) ≠ e := fun h => by
        rcases (triPaneEdge_eq_iff _ e).mp h with h' | h'
        · exact hno2.2 h'
        · exact hno2.1 h'
      have hs := hsame_stop P.cells.length f e.pane2 0 hngl2 hne2 hf
      rw [hshift f e.pane2 (k + 1) 0, hs]; rfl
    · by_cases heq2 : triCellExit p = e.pane2
      · have hglQ : triPaneEdge (triCellExit p) ∈ Q.glued := by
          rw [heq2, triPaneEdge_pane2]; exact List.mem_cons_self
        have h2ne1 : e.pane2 ≠ e.pane1 := by
          rw [← triEdge_pane2_opp]; exact (triOppPane_ne e.pane2).symm
        simp only [hglQ, ↓reduceIte]
        rw [heq2, triEdge_pane2_opp]
        simp only [h2ne1, ↓reduceIte]
        have hngl1 : triPaneEdge (P.triRay e.pane1) ∉ P.glued :=
          ((mem_bdryPanes_iff P _).mp (P.triRay_maps_to hb₁)).2
        have hne1 : triPaneEdge (P.triRay e.pane1) ≠ e := fun h => by
          rcases (triPaneEdge_eq_iff _ e).mp h with h' | h'
          · exact hno1.1 h'
          · exact hno1.2 h'
        have hs := hsame_stop P.cells.length f e.pane1 0 hngl1 hne1 hf
        rw [hshift f e.pane1 (k + 1) 0, hs]; rfl
      · have hne : triPaneEdge (triCellExit p) ≠ e := fun h => by
          rcases (triPaneEdge_eq_iff _ e).mp h with h' | h'
          · exact heq1 h'
          · exact heq2 h'
        have hnotQ : triPaneEdge (triCellExit p) ∉ Q.glued := by simp [Q, glueEdge, hngl, hne]
        simp [hnotQ, heq1, heq2]
  have hcross : ∀ (f₁ : Nat) (p : TriPane) (k : Nat),
      triPaneEdge (triRayTraceAux P f₁ p k).1 ∉ P.glued →
      (triRayTraceAux Q (f₁ + P.cells.length + 1) p k).1 =
        if (triRayTraceAux P f₁ p k).1 = e.pane1 then P.triRay e.pane2
        else if (triRayTraceAux P f₁ p k).1 = e.pane2 then P.triRay e.pane1
        else (triRayTraceAux P f₁ p k).1 := by
    intro f₁
    induction f₁ with
    | zero =>
      intro p k hngl
      simp only [triRayTraceAux, Nat.zero_add] at hngl ⊢
      exact hstop_case P.cells.length p k (Nat.le_refl _) hngl
    | succ f₁ ih =>
      intro p k hngl
      have hfuel : f₁ + 1 + P.cells.length + 1 = (f₁ + P.cells.length + 1) + 1 := by omega
      rw [hfuel]
      by_cases hgl : triPaneEdge (triCellExit p) ∈ P.glued
      · have hglQ : triPaneEdge (triCellExit p) ∈ Q.glued := List.mem_cons_of_mem e hgl
        simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
        simp only [hglQ, ↓reduceIte]
        exact ih (triOppPane (triCellExit p)) (k + 1) hngl
      · simp only [triRayTraceAux, hgl, ↓reduceIte] at hngl ⊢
        exact hstop_case (f₁ + P.cells.length + 1) p k (by omega) hgl
  intro p hpQ
  have hpP : p ∈ P.bdryPanes := by
    rw [mem_bdryPanes_iff] at hpQ ⊢
    exact ⟨hpQ.1, fun h => hpQ.2 (List.mem_cons_of_mem e h)⟩
  have hnglQ : triPaneEdge (Q.triRay p) ∉ Q.glued :=
    ((mem_bdryPanes_iff Q _).mp (Q.triRay_maps_to hpQ)).2
  have hnglP : triPaneEdge (P.triRay p) ∉ P.glued :=
    ((mem_bdryPanes_iff P _).mp (P.triRay_maps_to hpP)).2
  have hirrel := triRayTraceAux_fuel_irrel Q P.cells.length (P.cells.length + P.cells.length + 1) p 0 hnglQ (by omega)
  change (triRayTraceAux Q P.cells.length p 0).1 = _
  rw [← hirrel]
  exact hcross P.cells.length p 0 hnglP

/-- **Lemma 1 for Triangular-Grid Assemblies ($\mathcal{G}_3$):**
    Gluing a single internal edge `e` into `P` changes `cycleCount` by exact `±1`. -/
theorem cycleCount_glueEdge_eq_gluePerm (P : TriAssembly) (e : TriEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) :
    have hb₁ : e.pane1 ∈ P.billiardPerm.dom :=
      (mem_bdryPanes_iff P _).mpr ⟨h1, by rw [triPaneEdge_pane1]; exact he⟩
    have hb₂ : e.pane2 ∈ P.billiardPerm.dom :=
      (mem_bdryPanes_iff P _).mpr ⟨h2, by rw [triPaneEdge_pane2]; exact he⟩
    have hne : e.pane1 ≠ e.pane2 := by
      rw [← triEdge_pane1_opp]; exact (triOppPane_ne e.pane1).symm
    have hno1 : P.billiardPerm.f e.pane1 ≠ e.pane1 ∧ P.billiardPerm.f e.pane1 ≠ e.pane2 := by
      have h := P.tri_no_interior_loop hb₁; rw [triEdge_pane1_opp] at h; exact h
    have hno2 : P.billiardPerm.f e.pane2 ≠ e.pane2 ∧ P.billiardPerm.f e.pane2 ≠ e.pane1 := by
      have h := P.tri_no_interior_loop hb₂; rw [triEdge_pane2_opp] at h; exact h
    (P.glueEdge e he h1 h2).cycleCount =
      FinPerm.cycleCount (FinPerm.gluePerm P.billiardPerm e.pane1 e.pane2
        hb₁ hb₂ hne hno1.2 hno2.2 hno1.1 hno2.1) := by
  intro hb₁ hb₂ hne hno1 hno2
  apply FinPerm.cycleCount_eq_of_ext
  · intro x
    simp only [billiardPerm, FinPerm.ofLeftInv, FinPerm.gluePerm, List.mem_filter,
      decide_eq_true_iff, mem_bdryPanes_iff]
    constructor
    · rintro ⟨hxcell, hngl⟩
      have hxne1 : x ≠ e.pane1 := fun h => hngl (by rw [h, triPaneEdge_pane1]; exact List.mem_cons_self)
      have hxne2 : x ≠ e.pane2 := fun h => hngl (by rw [h, triPaneEdge_pane2]; exact List.mem_cons_self)
      exact ⟨⟨hxcell, fun h => hngl (List.mem_cons_of_mem e h)⟩, hxne1, hxne2⟩
    · rintro ⟨⟨hxcell, hnglP⟩, hxne1, hxne2⟩
      refine ⟨hxcell, ?_⟩
      intro hmem
      rcases List.mem_cons.mp hmem with hEq | hmem'
      · rcases (triPaneEdge_eq_iff x e).mp hEq with h | h
        · exact hxne1 h
        · exact hxne2 h
      · exact hnglP hmem'
  · intro x hx
    simp only [billiardPerm, FinPerm.ofLeftInv, FinPerm.gluePerm] at hx ⊢
    exact triRay_glueEdge P e he h1 h2 x hx

theorem cycleCount_glueEdge_pm_one (P : TriAssembly) (e : TriEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells) :
    (P.glueEdge e he h1 h2).cycleCount + 1 = P.cycleCount ∨
    (P.glueEdge e he h1 h2).cycleCount = P.cycleCount + 1 := by
  rw [cycleCount_glueEdge_eq_gluePerm P e he h1 h2]
  exact FinPerm.cycleCount_glue_pm_one _ _ _ _ _ _ _ _ _ _

theorem cycleCount_glueEdge_diff (P : TriAssembly) (e : TriEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells)
    (hdiff : ¬ FinPerm.SameCycle P.billiardPerm e.pane1 e.pane2) :
    (P.glueEdge e he h1 h2).cycleCount + 1 = P.cycleCount := by
  rw [cycleCount_glueEdge_eq_gluePerm P e he h1 h2]
  exact FinPerm.cycleCount_glue_diff _ _ _ _ _ _ _ _ _ _ hdiff

theorem cycleCount_glueEdge_same (P : TriAssembly) (e : TriEdge) (he : e ∉ P.glued)
    (h1 : e.pane1.1 ∈ P.cells) (h2 : e.pane2.1 ∈ P.cells)
    (hsame : FinPerm.SameCycle P.billiardPerm e.pane1 e.pane2) :
    (P.glueEdge e he h1 h2).cycleCount = P.cycleCount + 1 := by
  rw [cycleCount_glueEdge_eq_gluePerm P e he h1 h2]
  exact FinPerm.cycleCount_glue_same _ _ _ _ _ _ _ _ _ _ hsame

end TriAssembly

end Billiards.GridBilliards
