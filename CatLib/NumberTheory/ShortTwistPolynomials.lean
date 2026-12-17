/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:36:42 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # The two short indicator polynomials for pivotal rank four

Dong–Palcoux–Plessis, §4.2. The squared moduli of
`1+z+z²` and `(1+z)(1+z+z²)` bound the mass of twist one. -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexConjugate

private theorem short_spectrum (z : ℂ) (unit : ‖z‖=1) :
    ‖1+z+z^2‖^2=3+4*z.re+2*(z^2).re ∧
    ‖(1+z)*(1+z+z^2)‖^2=10+16*z.re+8*(z^2).re+2*(z^3).re := by
  have nz : z≠0 := by intro h; simp [h] at unit
  have ex : (1+z+z^2)*conj (1+z+z^2) =
      3+2*(z+conj z)+(z^2+conj (z^2)) := by
    simp only [map_add,map_one,map_pow,←Complex.inv_eq_conj unit,inv_pow]
    field_simp
    ring
  have ey : ((1+z)*(1+z+z^2))*conj ((1+z)*(1+z+z^2)) =
      10+8*(z+conj z)+4*(z^2+conj (z^2))+(z^3+conj (z^3)) := by
    simp only [map_add,map_mul,map_one,map_pow,←Complex.inv_eq_conj unit,inv_pow]
    field_simp
    ring
  rw [Complex.mul_conj'] at ex ey
  simp only [Complex.add_conj] at ex ey
  constructor <;> apply Complex.ofReal_injective
  · push_cast at ex ⊢
    linear_combination ex
  · push_cast at ey ⊢
    linear_combination ey

/-- The DPP second- and third-indicator estimates for any positive weighted
measure on the unit circle. The parameter `a` is the mass of twist one. -/
theorem short_indicator_atom_bounds {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (positive : ∀ i,0≤w i) (unit : ∀ i,‖z i‖=1) :
    let a := ∑ i, if z i=1 then w i else 0
    let m (n : ℕ) := ∑ i,w i*((z i)^n).re
    9*a≤3*(∑ i,w i)+4*m 1+2*m 2 ∧
    36*a≤10*(∑ i,w i)+16*m 1+8*m 2+2*m 3 := by
  classical
  intro a m
  have first (i) : 9*(if z i=1 then w i else 0) ≤
      3*w i+4*(w i*(z i).re)+2*(w i*((z i)^2).re) := by
    by_cases eq : z i=1
    · norm_num [eq]; ring_nf; rfl
    · rw [ite_eq_right eq,mul_zero]
      have h := mul_nonneg (positive i) (sq_nonneg ‖1+z i+(z i)^2‖)
      rw [(short_spectrum _ (unit i)).1] at h
      linarith only [h]
  have second (i) : 36*(if z i=1 then w i else 0) ≤
      10*w i+16*(w i*(z i).re)+8*(w i*((z i)^2).re)+2*(w i*((z i)^3).re) := by
    by_cases eq : z i=1
    · norm_num [eq]; ring_nf; rfl
    · rw [ite_eq_right eq,mul_zero]
      have h := mul_nonneg (positive i) (sq_nonneg ‖(1+z i)*(1+z i+(z i)^2)‖)
      rw [(short_spectrum _ (unit i)).2] at h
      linarith only [h]
  obtain ⟨h,j⟩ := And.intro
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => first i)
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => second i)
  simpa only [a,m,pow_one,Finset.sum_add_distrib,←Finset.mul_sum] using And.intro h j

end CatLib
