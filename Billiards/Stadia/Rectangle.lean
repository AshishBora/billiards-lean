/-
Copyright (c) 2026 Ashish Bora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ashish Bora
-/
import Billiards.Stadia.Monodromy

/-!
# Part IV, Module 4: Period-4 Cap-Only Rectangles in $S_p(a, h)$ (`Billiards/Stadia/Rectangle.lean`)

Formalizes **Theorem 4**: exact algebraic dichotomy for the unique cap-only Period-4 Rectangle in
symmetric superelliptical stadia $S_p(a, h)$ ($p > 1, a > 0, h \ge 0$):
- `rect_hyperbolic_ellipse`: universal hyperbolicity ($\operatorname{tr} > 2$) for all elliptical
  stadia $E(a, h)$ ($p = 2, h > 0$).
- `rect_hyperbolic_superelliptical`: universal hyperbolicity ($\operatorname{tr} > 2$) for all
  superelliptical stadia ($p > 2, a > 0, h \ge 0$).
- `rect_parabolic_line_p32`: exact degenerate $1{:}2$ parabolic line $\operatorname{tr}(H) \equiv -2$
  at $p = 3/2, a = 1$ for all $h \ge 0$.
- `rect_elliptic_lower_pocket` ($1 < p < 3/2, r = 1$) and `rect_elliptic_upper_pocket`
  ($3/2 < p < 2, r = 1$): exact algebraic iff conditions for linear ellipticity
  $0 < (c L_V - 2)(c L_H - 2) < 4$.
-/

namespace Billiards.Stadia

open Billiards.NoSlip

/-- **Theorem 4(a) (Elliptical Stadia $p = 2$):** For all $a > 0$, $h > 0$, and
$s = (a^2 + 1)^{3/2} > 0$, $\operatorname{tr}(H_{\text{rect}}) = 2 + 4 h s / a^4 > 2$
(universally hyperbolic). -/
theorem rect_hyperbolic_ellipse (a h s : Q) (ha : 0 < a) (hh : 0 < h) (hs : 0 < s) :
    2 < 2 + 4 * h * s / (a * a * a * a) := by
  have ha4 : 0 < a * a * a * a := Q.mul_pos (Q.mul_pos (Q.mul_pos ha ha) ha) ha
  have hnum : 0 < 4 * h * s := Q.mul_pos (Q.mul_pos (by decide) hh) hs
  have hterm : 0 < 4 * h * s / (a * a * a * a) := Q.div_pos_of_pos hnum ha4
  have hadd := Q.add_lt_add_right hterm 2
  rw [Q.zero_add, Q.add_comm] at hadd
  exact hadd

/-- **Theorem 4(b) (Superelliptical Stadia $p > 2$):** For all $p > 2$, $r > 0$, and $\Delta \ge 0$,
with $c L_V = 2(p - 1)(1 + r^{-1})$ and $c L_H = 2(p - 1)(1 + r) + \Delta$, we have
$4 < (c L_V - 2)(c L_H - 2)$, so $\operatorname{tr}(H_{\text{rect}}) > 2$ universally. -/
theorem rect_hyperbolic_superelliptical (p r delta : Q) (hp : 2 < p) (hr : 0 < r)
    (hdelta : 0 ≤ delta) :
    let cLV := 2 * (p - 1) * (1 + 1 / r)
    let cLH := 2 * (p - 1) * (1 + r) + delta
    4 < (cLV - 2) * (cLH - 2) := by
  intro cLV cLH
  have hr_ne : r ≠ 0 := Q.ne_of_gt hr
  have hp2 : 0 < p - 2 := Q.sub_pos.mpr hp
  have h2r_pos : 0 < 2 * r := Q.mul_pos (by decide) hr
  have h2ir_pos : 0 < 2 / r := Q.div_pos_of_pos (by decide) hr
  have hcLV : 2 / r < cLV - 2 := by
    rw [← Q.sub_pos]
    have heq : (cLV - 2) - 2 / r = 2 * (p - 2) + 2 * (p - 2) / r := by
      simp only [cLV]; grind
    rw [heq]
    exact Q.add_pos (Q.mul_pos (by decide) hp2) (Q.div_pos_of_pos (Q.mul_pos (by decide) hp2) hr)
  have hcLH : 2 * r < cLH - 2 := by
    rw [← Q.sub_pos]
    have heq : (cLH - 2) - 2 * r = 2 * (p - 2) + 2 * (p - 2) * r + delta := by
      simp only [cLH]; grind
    rw [heq]
    have hpos : 0 < 2 * (p - 2) + 2 * (p - 2) * r :=
      Q.add_pos (Q.mul_pos (by decide) hp2) (Q.mul_pos (Q.mul_pos (by decide) hp2) hr)
    have := Q.add_le_add_right hdelta (2 * (p - 2) + 2 * (p - 2) * r)
    rw [Q.zero_add, Q.add_comm delta] at this
    exact Q.lt_of_lt_of_le hpos this
  have h1 := Q.mul_lt_mul_of_pos_right hcLV h2r_pos
  have h2 := Q.mul_lt_mul_of_pos_left hcLH (Q.lt_trans h2ir_pos hcLV)
  have hprod : (2 / r) * (2 * r) = 4 := by grind
  rw [hprod] at h1
  exact Q.lt_trans h1 h2

/-- **Theorem 4(c) (Degenerate 1:2 Parabolic Line at $p = 3/2, a = 1$):** For all $c L_H \in \mathbb{Q}$,
$\operatorname{tr}(H_{\text{rect}}) \equiv -2$. -/
theorem rect_parabolic_line_p32 (cLH : Q) :
    (4 * ((3 : Q) / 2 - 1) - 2) * (cLH - 2) - 2 = -2 := by
  have h2 : (2 : Q) ≠ 0 := by decide
  grind

/-- **Theorem 4(d) (Sub-Elliptical Lower Pocket $1 < p < 3/2$, $a = 1$):**
With $c L_V = 4(p - 1)$ and $c L_H = 4(p - 1) + H$ ($H \ge 0$), the Period-4 Rectangle is linearly
elliptic ($0 < (c L_V - 2)(c L_H - 2) < 4$) iff $H < 2(3 - 2p)$. -/
theorem rect_elliptic_lower_pocket (p H : Q) (hp1 : 1 < p) (hp2 : p < (3 : Q) / 2) (hH : 0 ≤ H) :
    let cLV := 4 * (p - 1)
    let cLH := 4 * (p - 1) + H
    (0 < (cLV - 2) * (cLH - 2) ∧ (cLV - 2) * (cLH - 2) < 4) ↔
    H < 2 * (3 - 2 * p) := by
  intro cLV cLH
  have h2 : (2 : Q) ≠ 0 := by decide
  have h3m2p_pos : 0 < 3 - 2 * p := by
    have hmul := Q.mul_lt_mul_of_pos_left hp2 (by decide : (0 : Q) < 2)
    have hr : 2 * ((3 : Q) / 2) = 3 := by grind
    rw [hr] at hmul
    exact Q.sub_pos.mpr hmul
  have hnegV : 0 < 2 - cLV := by
    have heq : 2 - cLV = 2 * (3 - 2 * p) := by simp only [cLV]; grind
    rw [heq]; exact Q.mul_pos (by decide) h3m2p_pos
  have hnegV_lt2 : 2 - cLV < 2 := by
    rw [← Q.sub_pos]
    have heq : 2 - (2 - cLV) = 4 * (p - 1) := by simp only [cLV]; grind
    rw [heq]; exact Q.mul_pos (by decide) (Q.sub_pos.mpr hp1)
  have hprod_eq : (cLV - 2) * (cLH - 2) = (2 - cLV) * (2 - cLH) := by grind
  rw [hprod_eq]
  constructor
  · rintro ⟨hpos, _⟩
    have hnegH : 0 < 2 - cLH := by
      have hdiv := Q.div_pos_of_pos hpos hnegV
      have hne : 2 - cLV ≠ 0 := Q.ne_of_gt hnegV
      have heq : (2 - cLV) * (2 - cLH) / (2 - cLV) = 2 - cLH := by grind
      rw [heq] at hdiv; exact hdiv
    have heq : 2 - cLH = 2 * (3 - 2 * p) - H := by simp only [cLH]; grind
    rw [heq, Q.sub_pos] at hnegH
    exact hnegH
  · intro hlt
    have hnegH : 0 < 2 - cLH := by
      have heq : 2 - cLH = 2 * (3 - 2 * p) - H := by simp only [cLH]; grind
      rw [heq]; exact Q.sub_pos.mpr hlt
    have hnegH_le : 2 - cLH ≤ 2 - cLV := by
      rw [← Q.sub_nonneg]
      have heq : (2 - cLV) - (2 - cLH) = H := by simp only [cLV, cLH]; grind
      rw [heq]; exact hH
    have hnegH_lt2 : 2 - cLH < 2 := Q.lt_of_le_of_lt hnegH_le hnegV_lt2
    refine ⟨Q.mul_pos hnegV hnegH, ?_⟩
    have h1 := Q.mul_lt_mul_of_pos_left hnegH_lt2 hnegV
    have h2' := Q.mul_lt_mul_of_pos_right hnegV_lt2 (by decide : (0 : Q) < 2)
    have h4 : (2 : Q) * 2 = 4 := by decide
    rw [h4] at h2'
    exact Q.lt_trans h1 h2'

/-- **Theorem 4(e) (Sub-Elliptical Upper Pocket $3/2 < p < 2$, $a = 1$):**
With $c L_V = 4(p - 1)$ and $c L_H = 4(p - 1) + H$ ($H \ge 0$), the Period-4 Rectangle is linearly
elliptic ($0 < (c L_V - 2)(c L_H - 2) < 4$) iff $H < \frac{2}{2p - 3} - 2(2p - 3)$. -/
theorem rect_elliptic_upper_pocket (p H : Q) (hp1 : (3 : Q) / 2 < p) (_hp2 : p < 2) (hH : 0 ≤ H) :
    let cLV := 4 * (p - 1)
    let cLH := 4 * (p - 1) + H
    (0 < (cLV - 2) * (cLH - 2) ∧ (cLV - 2) * (cLH - 2) < 4) ↔
    H < 2 / (2 * p - 3) - 2 * (2 * p - 3) := by
  intro cLV cLH
  have h2 : (2 : Q) ≠ 0 := by decide
  have h2pos : (0 : Q) < 2 := by decide
  have h2pm3_pos : 0 < 2 * p - 3 := by
    have hmul := Q.mul_lt_mul_of_pos_left hp1 h2pos
    have hl : 2 * ((3 : Q) / 2) = 3 := by grind
    rw [hl] at hmul
    exact Q.sub_pos.mpr hmul
  have h2pm3_ne : 2 * p - 3 ≠ 0 := Q.ne_of_gt h2pm3_pos
  have hcLV_eq : cLV - 2 = 2 * (2 * p - 3) := by simp only [cLV]; grind
  have hcLH_eq : cLH - 2 = 2 * (2 * p - 3) + H := by simp only [cLH]; grind
  have h2_2pm3_pos : 0 < 2 * (2 * p - 3) := Q.mul_pos h2pos h2pm3_pos
  have hcLH_pos : 0 < 2 * (2 * p - 3) + H := by
    have := Q.add_le_add_right hH (2 * (2 * p - 3))
    rw [Q.zero_add, Q.add_comm H] at this
    exact Q.lt_of_lt_of_le h2_2pm3_pos this
  rw [hcLV_eq, hcLH_eq]
  constructor
  · rintro ⟨_, hlt⟩
    have hdiv := Q.div_lt_div_of_pos_right hlt h2_2pm3_pos
    have hl : 2 * (2 * p - 3) * (2 * (2 * p - 3) + H) / (2 * (2 * p - 3)) =
        2 * (2 * p - 3) + H := by grind
    have hr : 4 / (2 * (2 * p - 3)) = 2 / (2 * p - 3) := by grind
    rw [hl, hr] at hdiv
    have hsub := Q.add_lt_add_right hdiv (-(2 * (2 * p - 3)))
    have hl2 : 2 * (2 * p - 3) + H + -(2 * (2 * p - 3)) = H := by grind
    have hr2 : 2 / (2 * p - 3) + -(2 * (2 * p - 3)) = 2 / (2 * p - 3) - 2 * (2 * p - 3) := rfl
    rw [hl2, hr2] at hsub; exact hsub
  · intro hlt
    refine ⟨Q.mul_pos h2_2pm3_pos hcLH_pos, ?_⟩
    have hadd := Q.add_lt_add_right hlt (2 * (2 * p - 3))
    have hl : H + 2 * (2 * p - 3) = 2 * (2 * p - 3) + H := by grind
    have hr : (2 / (2 * p - 3) - 2 * (2 * p - 3)) + 2 * (2 * p - 3) = 2 / (2 * p - 3) := by grind
    rw [hl, hr] at hadd
    have hmul := Q.mul_lt_mul_of_pos_left hadd h2_2pm3_pos
    have hr2 : 2 * (2 * p - 3) * (2 / (2 * p - 3)) = 4 := by grind
    rw [hr2] at hmul; exact hmul

-- ============================================================================
-- Non-Vacuity Witnesses (Kernel-Checked Concrete Instantiations)
-- ============================================================================

/-- Non-vacuity witness for `rect_hyperbolic_ellipse`: $a = 1, h = 1, s = 1$. -/
example : (2 : Q) < 2 + 4 * 1 * 1 / (1 * 1 * 1 * 1) :=
  rect_hyperbolic_ellipse 1 1 1 (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `rect_hyperbolic_superelliptical`: $p = 3, r = 1, \Delta = 0$. -/
example :
    let cLV := 2 * ((3 : Q) - 1) * (1 + 1 / 1)
    let cLH := 2 * ((3 : Q) - 1) * (1 + 1) + 0
    4 < (cLV - 2) * (cLH - 2) :=
  rect_hyperbolic_superelliptical 3 1 0 (by decide) (by decide) (by decide)

/-- Non-vacuity witness for `rect_elliptic_lower_pocket`: $p = 6/5, a = 1, h = 0$
(`cLV = cLH = 4/5`, `tr(H) = -14/25 ∈ (-2, 2)`). -/
example :
    let cLV := 4 * ((6 : Q) / 5 - 1)
    let cLH := 4 * ((6 : Q) / 5 - 1) + 0
    0 < (cLV - 2) * (cLH - 2) ∧ (cLV - 2) * (cLH - 2) < 4 := by
  exact (rect_elliptic_lower_pocket ((6 : Q) / 5) 0 (by decide) (by decide) (by decide)).mpr
    (by decide)

/-- Non-vacuity witness for `rect_elliptic_upper_pocket`: $p = 7/4, a = 1, h = 0$
(`cLV = cLH = 3`, `tr(H) = -1 ∈ (-2, 2)`). -/
example :
    let cLV := 4 * ((7 : Q) / 4 - 1)
    let cLH := 4 * ((7 : Q) / 4 - 1) + 0
    0 < (cLV - 2) * (cLH - 2) ∧ (cLV - 2) * (cLH - 2) < 4 := by
  exact (rect_elliptic_upper_pocket ((7 : Q) / 4) 0 (by decide) (by decide) (by decide)).mpr
    (by decide)

end Billiards.Stadia
