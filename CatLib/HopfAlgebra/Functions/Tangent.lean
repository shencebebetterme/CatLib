/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:05:34 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Characters
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Tangent vectors at the characters of a finite Hopf algebra (EGNO 5.9.3)

A tangent functional at a character extends by translation to an honest
derivation of the coordinate algebra. Its evaluation at the original point
recovers the tangent functional. In characteristic zero, the finite-dimensional
derivation lemma of Tannaka reconstruction therefore kills every tangent.
-/

@[expose] public section
noncomputable section
namespace CatLib

open Coalgebra Module WithConv
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [CommRing H]

/-- Convolution on the left by a character translates a Leibniz rule. -/
theorem conv_leibniz [Bialgebra k H] (u : H →ₐ[k] H) (f d : H →ₗ[k] H)
    (hd : ∀ x y, d (x*y) = f x * d y + d x * f y) (x y : H) :
    let U := toConv u.toLinearMap
    (U * toConv d) (x*y) = (U * toConv f) x * (U * toConv d) y +
      (U * toConv d) x * (U * toConv f) y := by
  dsimp only
  simp only [LinearMap.convMul_apply, Bialgebra.comul_mul]
  generalize comul (R := k) x = a
  generalize comul (R := k) y = b
  induction a with
  | tmul p q =>
    induction b with
    | tmul r s =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
        LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul, hd, mul_add]
      congr 1 <;> ac_rfl
    | add b c hb hc =>
      simp only [mul_add, map_add, hb, hc]
      exact add_add_add_comm ..
  | add a c ha hc =>
    simp only [add_mul, map_add, ha, hc]
    exact add_add_add_comm ..

namespace FiniteFunctions
variable [HopfAlgebra k H]

/-- The tangent space of a finite commutative Hopf algebra at any rational point
vanishes in characteristic zero. Algebraic closure is unnecessary here. -/
theorem tangent_eq_zero [CharZero k] [FiniteDimensional k H]
    (χ : H →ₐ[k] k) (d : Dual k H) (hd : ∀ a b, d (a*b) = χ a * d b + d a * χ b) :
    d = 0 := by
  let g := toConv χ
  let a := toConv g.ofConv.toLinearMap
  let b := toConv (g⁻¹).ofConv.toLinearMap
  have ab : a * b = 1 := by simp only [a, b, ← AlgHom.toLinearMap_convMul, mul_inv_cancel,
    AlgHom.toLinearMap_convOne]
  have ba : b * a = 1 := by simp only [a, b, ← AlgHom.toLinearMap_convMul, inv_mul_cancel,
    AlgHom.toLinearMap_convOne]
  let j := (Algebra.ofId k H).convPostcomp (C := H)
  let p := χ.convPostcomp (C := H)
  let i := toConv (LinearMap.id : H →ₗ[k] H)
  let u := (toConv (AlgHom.id k H) * toConv ((Algebra.ofId k H).comp (g⁻¹).ofConv)).ofConv
  have uj : toConv u.toLinearMap * j a = i := by
    change i * j b * j a = i
    rw [mul_assoc, ← map_mul, ba, map_one, mul_one]
  have pj (f : WithConv (Dual k H)) : p (j f) = f := by
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    change χ (algebraMap k H (f x)) = f x
    simp
  let D := toConv u.toLinearMap * j (toConv d)
  have leibniz (x y : H) : D.ofConv (x*y) = x • D.ofConv y + y • D.ofConv x := by
    have ht (r s : H) : (j (toConv d)).ofConv (r*s) =
        (j a).ofConv r * (j (toConv d)).ofConv s +
          (j (toConv d)).ofConv r * (j a).ofConv s := by
      change algebraMap k H (d (r*s)) = algebraMap k H (χ r) * algebraMap k H (d s) +
        algebraMap k H (d r) * algebraMap k H (χ s)
      rw [hd, map_add, map_mul, map_mul]
    have h := conv_leibniz u _ _ ht x y
    dsimp only [toConv_ofConv] at h
    rw [uj] at h
    exact h.trans (congrArg (x * D.ofConv y + ·) (mul_comm (D.ofConv x) y))
  have recovers : p D = toConv d := by
    change p (i * j b * j (toConv d)) = _
    rw [map_mul, map_mul, pj, pj, show p i = a from rfl, ab, one_mul]
  apply LinearMap.ext
  intro x
  have h := Tannaka.character_derivation_eq_zero (Derivation.mk' D.ofConv leibniz) χ x
  change (p D).ofConv x = 0 at h
  rw [recovers] at h
  exact h

/-- Characters separate points in a finite commutative Hopf algebra in
characteristic zero over an algebraically closed base. -/
theorem character_separates [CharZero k] [IsAlgClosed k] [FiniteDimensional k H]
    (x : H) (hx : x ≠ 0) : ∃ χ : H →ₐ[k] k, χ x ≠ 0 :=
  Tannaka.character_separates tangent_eq_zero x hx

end FiniteFunctions
end CatLib
