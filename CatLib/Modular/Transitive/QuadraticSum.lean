/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:27:29 +08:00
-/
module

public import CatLib.Modular.Transitive.SquareLabels
public import Mathlib.Analysis.RCLike.Basic

/-! # Quadratic Gauss sums on the square labels -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open AddChar
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

theorem quadratic_norm {ψ : AddChar (ZMod p) ℂ} (prim : IsPrimitiveRoot (ψ 1) p)
    (two : (2:ZMod p) ≠ 0) :
    (∑ a, ψ (a^2)) * conj (∑ a, ψ (a^2)) = p := by
  have np : ψ.IsPrimitive := zmod_char_primitive_of_eq_one_only_at_zero p ψ fun a e =>
    PrimeFourier.injective prim (e.trans ψ.map_zero_eq_one.symm)
  let g : ZMod p × ZMod p → ZMod p × ZMod p := fun a => (a.1+a.2,a.1-a.2)
  have inj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have e1 : a+b = c+d := congrArg Prod.fst e
    have e2 : a-b = c-d := congrArg Prod.snd e
    exact Prod.ext (mul_left_cancel₀ two (show 2*a = 2*c by linear_combination e1+e2))
      (mul_left_cancel₀ two (show 2*b = 2*d by linear_combination e1-e2))
  let e := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
  rw [map_sum,Finset.sum_mul_sum,← Fintype.sum_prod_type']
  calc
    _ = ∑ z : ZMod p × ZMod p, ψ (z.1*z.2) := by
      apply Fintype.sum_equiv e
      rintro ⟨a,b⟩
      change ψ (a^2) * conj (ψ (b^2)) = ψ ((a+b)*(a-b))
      rw [← map_neg_eq_conj,← map_add_eq_mul]
      congr 1
      ring
    _ = (p:ℂ) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp_rw [sum_mulShift _ np]
      simp

variable {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime] {u : I} {x : I → ZMod p}
namespace SquareLabels
variable (h : SquareLabels u x)
include h

theorem double (F : ZMod p → ℂ) :
    ∑ a, F (a^2) = F 0 + 2*∑ i, F (x i) := by
  have parts (a : ZMod p) : F (a^2) = (if a = 0 then F 0 else 0) +
      ∑ i, if a^2 = x i then F (x i) else 0 := by
    by_cases e : a = 0
    · simp [e,fun j => Ne.symm (h.nonzero j)]
    obtain ⟨i,hi⟩ := h.hit (Units.mk0 a e)
    change x i = a^2 at hi
    simp [e,← hi,h.inj.eq_iff]
  have fibers (i : I) : (∑ a : ZMod p, if a^2 = x i then F (x i) else 0) = 2*F (x i) := by
    obtain ⟨v,e⟩ := h.root i
    have ne : (v:ZMod p) ≠ -(v:ZMod p) := by
      intro eq
      exact mul_ne_zero h.two v.ne_zero (by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp eq)
    have pair : (Finset.univ.filter fun a : ZMod p => a^2 = x i) = {(v:ZMod p),-(v:ZMod p)} := by
      ext a
      simp [e,sq_eq_sq_iff_eq_or_eq_neg]
    rw [← Finset.sum_filter,pair,Finset.sum_pair ne,two_mul]
  simp_rw [parts,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq',Finset.sum_comm]
  simp [fibers,Finset.mul_sum]

theorem rank : (p : ℂ) = 1 + 2 * (Fintype.card I:ℂ) := by
  simpa using h.double (fun _ => 1)

theorem gauss {ψ : AddChar (ZMod p) ℂ} (prim : IsPrimitiveRoot (ψ 1) p) :
    let A := ∑ i, ψ (x i)
    let G := ∑ a, ψ (a^2)
    A ≠ 0 ∧ (Fintype.card I:ℂ) - conj A = conj G * A := by
  let A := ∑ i, ψ (x i)
  let G := ∑ a, ψ (a^2)
  have e : G = 1+2*A := (h.double ψ).trans (by rw [map_zero_eq_one])
  have n : G*conj G = p := quadratic_norm prim h.two
  constructor
  · intro z
    change A = 0 at z
    rw [e,z] at n
    apply (Fact.out : p.Prime).ne_one
    exact_mod_cast (show (p:ℂ) = 1 by simpa using n.symm)
  · change (Fintype.card I:ℂ) - conj A = conj G * A
    rw [h.rank] at n
    rw [e,map_add,map_one,map_mul,map_ofNat] at n ⊢
    linear_combination -n/2

end SquareLabels

end CatLib.Transitive
