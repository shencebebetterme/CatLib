/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.Character
public import CatLib.FusionRing.Table.Spectral
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! # Rational global Frobenius–Perron dimensions in rank three

For the self-dual presentation the Casimir gives a rational linear relation
between the positive dimensions. Multiplication by the first simple gives a
second relation. When both mixed coefficients are positive, solving the two
equations contradicts the constant term of the simple dimension polynomial.
-/

@[expose] public section

namespace CatLib.RankThree

open Polynomial

private theorem integer_cubic_root (a b c : ℤ) (q : ℚ)
    (h : q^3 = a*q^2 + b*q + c) : ∃ z : ℤ, (z : ℚ) = q := by
  let f : ℤ[X] := X^3 - (C a * X^2 + C b * X + C c)
  have monic : f.Monic := by
    apply monic_X_pow_sub
    compute_degree
    norm_num
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨f, monic, ?_⟩
  change aeval q f = 0
  simpa [f, sub_eq_zero] using h

private theorem dimension_cubic (k l m : ℕ) {x y : ℝ}
    (hxx : x^2 = 1 + m*x + k*y) (hxy : x*y = k*x + l*y) :
    x^3 = (m+l : ℤ)*x^2 + ((k : ℤ)^2 + 1 - l*m)*x + (-(l : ℤ)) := by
  push_cast
  linear_combination (x-(l : ℝ))*hxx + (k : ℝ)*hxy

private theorem irrational_of_mixed (k l m : ℕ) (hk : 0 < k) (hl : 0 < l)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxx : x^2 = 1 + m*x + k*y) (hxy : x*y = k*x + l*y) :
    ¬ ∃ q : ℚ, x = q := by
  rintro ⟨q, rfl⟩
  have cubic := dimension_cubic k l m hxx hxy
  let a : ℤ := m+l
  let b : ℤ := (k : ℤ)^2+1-l*m
  let c : ℤ := -(l : ℤ)
  have cubic' : (q : ℝ)^3 = a*(q : ℝ)^2+b*(q : ℝ)+c := by simpa [a,b,c] using cubic
  have hq : q^3 = a*q^2+b*q+c := by exact_mod_cast cubic'
  obtain ⟨z, hz⟩ := integer_cubic_root a b c q hq
  subst q
  have hz' : z^3 = a*z^2+b*z+c := by exact_mod_cast hq
  have div : z ∣ (l : ℤ) := ⟨a*z+b-z^2, by dsimp [c] at hz'; linear_combination hz'⟩
  have le : (z : ℝ) ≤ l := by
    exact_mod_cast Int.le_of_dvd (show (0 : ℤ) < l by exact_mod_cast hl) div
  have lt : 0 < (z-l : ℝ)*y := by
    push_cast at hxy hx
    nlinarith only [hxy, mul_pos (by exact_mod_cast hk : (0 : ℝ) < k) hx]
  exact (not_lt_of_ge le) (lt_of_sub_pos (pos_of_mul_pos_left lt hy.le))

private theorem rational_of_casimir (k l m n : ℕ) (hk : 0 < k) (hl : 0 < l)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxx : x^2 = 1+m*x+k*y) (hyy : y^2 = 1+l*x+n*y) (hxy : x*y = k*x+l*y)
    (q : ℚ) (hd : 1+x^2+y^2 = q) : ∃ r : ℚ, x = r := by
  let a : ℚ := m+l
  let b : ℚ := k+n
  let u : ℚ := a*m+b*k
  let v : ℚ := a*k+b*l
  let h : ℚ := q-3
  have first : (h : ℝ) = a*x+b*y := by
    push_cast [h, a, b]
    linear_combination hxx + hyy - hd
  have second : (h : ℝ)*x = a+u*x+v*y := by
    calc
      _ = ((a : ℝ)*x+b*y)*x := by rw [first]
      _ = _ := by
        push_cast [u,v]
        linear_combination (a : ℝ)*hxx + (b : ℝ)*hxy
  have ha : (0 : ℝ) < a := by push_cast [a]; positivity
  have hb : (0 : ℝ) < b := by push_cast [b]; positivity
  have hv : (0 : ℝ) < v := by push_cast [v]; positivity
  have hu : (0 : ℝ) < h-u := by
    apply pos_of_mul_pos_left (b := x) _ hx.le
    nlinarith only [second, ha, mul_pos hv hy]
  have den : (0 : ℝ) < ((h : ℝ)-u)*b+v*a := by positivity
  refine ⟨(a*b+v*h)/((h-u)*b+v*a), ?_⟩
  push_cast
  apply (eq_div_iff den.ne').mpr
  linear_combination (b : ℝ)*second - (v : ℝ)*first

private theorem near_group_of_rational (m : ℕ) {x : ℝ} (hx : 0 < x)
    (hxx : x^2 = 2+m*x) (q : ℚ) (hd : 2+x^2 = q) : m ≤ 1 := by
  by_cases hm : m = 0
  · omega
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  let r : ℚ := (q-4)/m
  have hr : x = r := by
    push_cast [r]
    apply (eq_div_iff hm').mpr
    linarith
  have eqr : r^2 = 2 + (m : ℚ)*r := by rw [hr] at hxx; exact_mod_cast hxx
  have cubic : r^3 = (m : ℤ)*r^2+(2 : ℤ)*r+(0 : ℤ) := by
    push_cast
    linear_combination r*eqr
  obtain ⟨z,hz⟩ := integer_cubic_root _ _ _ _ cubic
  rw [← hz] at eqr
  have eqz : z^2 = 2 + (m : ℤ)*z := by exact_mod_cast eqr
  have dz : z ∣ (2 : ℤ) := ⟨z-m, by linear_combination -eqz⟩
  have hzle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) dz
  have hzpos : (0 : ℤ) < z := by
    rw [hr, ← hz] at hx
    exact_mod_cast hx
  interval_cases z <;> norm_num at eqz <;> omega

/-- The three character equations and the global dimension in the presentation basis. -/
theorem Parameters.dimension_equations (p : Parameters) :
    let x := p.dimension 1
    let y := p.dimension 2
    x^2 = 1+p.m*x+p.k*y ∧ y^2 = 1+p.l*x+p.n*y ∧ x*y = p.k*x+p.l*y ∧
      (selfDualTable p.k p.l p.m p.n).globalFPDim = 1+x^2+y^2 := by
  let d := p.dimension
  have hd := p.dimension_character
  have hu := hd.map_mul 0 0
  simp [selfDualTable, Fin.sum_univ_three] at hu
  have h0 : d 0 = 1 := (mul_eq_left₀ (hd.positive 0).ne').mp hu
  have hxx := hd.map_mul 1 1
  have hyy := hd.map_mul 2 2
  have hxy := hd.map_mul 1 2
  change _ * _ = ∑ j, _ * d j at hxx hyy hxy
  simp [selfDualTable, Fin.sum_univ_three, ← pow_two, h0] at hxx hyy hxy
  refine ⟨by linarith only [hxx], by linarith only [hyy], hxy, ?_⟩
  simp [FusionTable.globalFPDim, Fin.sum_univ_three, hd.fpDim_eq, ← show d = p.dimension from rfl, h0]

/-- Rational global dimension leaves exactly the two near-group multiplicities
zero and one, up to swapping the nontrivial simples. -/
theorem Parameters.coefficients_of_rational_globalFPDim (p : Parameters) (q : ℚ)
    (hq : (selfDualTable p.k p.l p.m p.n).globalFPDim = q) :
    (p.k = 1 ∧ p.l = 0 ∧ p.n = 0 ∧ p.m ≤ 1) ∨
      (p.l = 1 ∧ p.k = 0 ∧ p.m = 0 ∧ p.n ≤ 1) := by
  let d := p.dimension
  have hd := p.dimension_character
  obtain ⟨hxx,hyy,hxy,hglobal⟩ := p.dimension_equations
  have hD := hglobal.symm.trans hq
  have near (x y : ℝ) (m : ℕ) (hx : 0 < x) (hy : 0 < y)
      (hxx : x^2 = 1+m*x+y) (hxy : x*y = x) (hD : 1+x^2+y^2 = q) : m ≤ 1 := by
    have y1 : y = 1 := (mul_eq_left₀ hx.ne').mp hxy
    subst y
    apply near_group_of_rational m hx _ q _ <;> linarith
  by_cases hl : p.l = 0
  · obtain ⟨hk, hn⟩ := p.near_group hl
    exact Or.inl ⟨hk, hl, hn, near _ _ _ (hd.positive 1) (hd.positive 2)
      (by simpa [hk, add_assoc, add_comm, add_left_comm] using hxx)
      (by simpa [hk,hl] using hxy) hD⟩
  by_cases hk : p.k = 0
  · obtain ⟨hl', hm⟩ := p.swap.near_group hk
    change p.l = 1 at hl'
    change p.m = 0 at hm
    exact Or.inr ⟨hl', hk, hm, near _ _ _ (hd.positive 2) (hd.positive 1)
      (by simpa [hl', add_assoc, add_comm, add_left_comm] using hyy)
      (by simpa [hk,hl', mul_comm] using hxy)
      (by linarith only [hD])⟩
  have fx : (d 1)^2 = 1+p.m*d 1+p.k*d 2 := by linarith only [hxx]
  have fy : (d 2)^2 = 1+p.l*d 1+p.n*d 2 := by linarith only [hyy]
  exact False.elim (irrational_of_mixed _ _ _ (by omega : 0 < p.k) (by omega : 0 < p.l)
    (hd.positive 1) (hd.positive 2) fx hxy (rational_of_casimir _ _ _ _ (by omega) (by omega)
      (hd.positive 1) (hd.positive 2) fx fy hxy q hD))

/-- The global dimension of a near-group table from its positive quadratic root. -/
theorem near_group_globalFPDim (m : ℕ) (x : ℝ) (hx : 0 < x)
    (h : x^2 = 2+m*x) : (selfDualTable 1 0 m 0).globalFPDim = 2+x^2 := by
  let d : Fin 3 → ℝ := ![1,x,1]
  have hd : (selfDualTable 1 0 m 0).DimensionCharacter d := by
    constructor
    · intro i
      fin_cases i <;> simp [d,hx]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [selfDualTable, Fin.sum_univ_three,d]
      nlinarith only [h]
  simp [FusionTable.globalFPDim, Fin.sum_univ_three, hd.fpDim_eq, d]
  ring

theorem ising_globalFPDim : (selfDualTable 1 0 0 0).globalFPDim = 4 := by
  rw [near_group_globalFPDim 0 (Real.sqrt 2) (by positivity) (by norm_num)]
  norm_num

theorem repS3_globalFPDim : (selfDualTable 1 0 1 0).globalFPDim = 6 := by
  rw [near_group_globalFPDim 1 2 (by norm_num) (by norm_num)]
  norm_num

theorem pointed_globalFPDim : pointedTable.globalFPDim = 3 := by
  have hd : pointedTable.DimensionCharacter (fun _ => 1) := by
    constructor
    · intro i
      norm_num
    · intro i j
      simp [pointedTable, FusionTable.ofAdd]
  simp [FusionTable.globalFPDim, hd.fpDim_eq]
end CatLib.RankThree
