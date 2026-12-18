/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:28:11 +08:00
-/
module

public import CatLib.Modular.Transitive.QuadraticSum

/-! # The normalization constant from the unipotent trace -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open AddChar
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

def sine {p : ℕ} (ψ : AddChar (ZMod p) ℂ) (a : ZMod p) : ℂ := ψ (2*a) - ψ (-(2*a))

theorem sine_conj (ψ : AddChar (ZMod p) ℂ) (a : ZMod p) : conj (sine ψ a) = -sine ψ a := by
  simp only [sine,map_sub,← map_neg_eq_conj,neg_neg,neg_sub]

theorem sine_ne {ψ : AddChar (ZMod p) ℂ} (prim : IsPrimitiveRoot (ψ 1) p)
    (two : (2:ZMod p) ≠ 0) {a : ZMod p} (nz : a ≠ 0) : sine ψ a ≠ 0 := by
  intro e
  have eq := PrimeFourier.injective prim (sub_eq_zero.mp e)
  exact mul_ne_zero two (mul_ne_zero two nz) (by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp eq)

variable {I : Type*} [Fintype I] {p : ℕ} [Fact p.Prime] {u : I} {x : I → ZMod p}
namespace SquareLabels
variable (h : SquareLabels u x)
include h

theorem weight {ψ : AddChar (ZMod p) ℂ} (prim : IsPrimitiveRoot (ψ 1) p)
    {d t : I → ℂ} (diag : ∀ i, d i * sine ψ 1 = sine ψ (x i))
    (val : ∀ i, (t i)⁻¹ = ψ (x i - 1)) {g : ℂ}
    (unip : ∑ i, d i * t i ^ 2 = g * ∑ i, (t i)⁻¹) :
    -(g * conj g) * sine ψ 1 ^ 2 = p := by
  let A := ∑ i, ψ (x i)
  let G := ∑ a, ψ (a^2)
  obtain ⟨ne,gauss⟩ := h.gauss prim
  have terms (i : I) :
      d i * t i ^ 2 * sine ψ 1 = ψ 2 * (1 - conj (ψ (4*x i))) := by
    have tval : t i = ψ (-(x i - 1)) := by rw [map_neg_eq_inv,← val,inv_inv]
    rw [mul_right_comm,diag,tval,sine,sub_mul,sq,← map_add_eq_mul,← map_add_eq_mul,
      ← map_add_eq_mul,← map_neg_eq_conj,mul_sub,mul_one,← map_add_eq_mul]
    congr 2 <;> ring
  have sum : ∑ i, ψ (4*x i) = A := by
    let v := Units.mk0 (2:ZMod p) h.two
    obtain ⟨e,he⟩ := h.perm v
    apply Fintype.sum_equiv e
    intro i
    rw [he,show (v:ZMod p)^2 = 4 by change (2:ZMod p)^2 = 4;ring]
  have inv : ∑ i, (t i)⁻¹ = ψ (-1)*A := by
    unfold A
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [val,← map_add_eq_mul,add_comm,← sub_eq_add_neg]
  have eq := Finset.sum_congr (rfl : (Finset.univ : Finset I) = _) (fun i _ => terms i)
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_one,Finset.card_univ,← map_sum,sum,gauss,unip,inv] at eq
  have main : g * sine ψ 1 = ψ (2+1) * conj G := by
    apply mul_right_cancel₀ (mul_ne_zero (show ψ (-1) ≠ 0 from by
      intro hz
      have bad := ψ.map_add_eq_mul (-1) 1
      rw [hz,neg_add_cancel,map_zero_eq_one,zero_mul] at bad
      exact one_ne_zero bad) ne)
    change g * (ψ (-1) * A) * sine ψ 1 = ψ 2 * (conj G * A) at eq
    calc
      _ = g * (ψ (-1) * A) * sine ψ 1 := by ring
      _ = ψ 2 * (conj G * A) := eq
      _ = _ := by
        rw [show ψ 2 = ψ (2+1)*ψ (-1) by rw [← map_add_eq_mul,add_neg_cancel_right]]
        ring
  have norm := congrArg (fun y : ℂ => y * conj y) main
  rw [map_mul,sine_conj,map_mul,starRingEnd_self_apply] at norm
  calc
    _ = g * sine ψ 1 * (conj g * -sine ψ 1) := by ring
    _ = _ := norm
    _ = ψ (2+1) * conj (ψ (2+1)) * (G * conj G) := by ring
    _ = _ := by rw [← map_neg_eq_conj,← map_add_eq_mul,add_neg_cancel,map_zero_eq_one,one_mul]
                exact quadratic_norm prim h.two

end SquareLabels

end CatLib.Transitive
