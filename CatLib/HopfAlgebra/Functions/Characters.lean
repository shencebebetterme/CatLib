/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:06:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Basic
public import CatLib.TensorCategory.Tannaka.GroupLikes
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Bialgebra.Equiv

/-! # A finite monoid is recovered from its algebra of functions (EGNO 5.9.3) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions

open WithConv Module FiniteDual
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable {k H A : Type*} [Field k] [Ring H] [Bialgebra k H] [Ring A] [Bialgebra k A]

/-- The character monoid of a finite-dimensional bialgebra is finite. -/
scoped instance finiteCharacters [FiniteDimensional k H] : Finite (WithConv (H →ₐ[k] k)) :=
  Finite.of_injective _ ofConv_injective

theorem card_characters_le [FiniteDimensional k H] :
    Nat.card (WithConv (H →ₐ[k] k)) ≤ finrank k H := by
  rw [Nat.card_congr (WithConv.equiv _)]
  exact card_algHom_le_finrank k H k

/-- Evaluation of the convolution product of two algebra characters. -/
theorem mul_apply (x y : WithConv (H →ₐ[k] k)) (a : H) :
    (x*y) a = pair x.ofConv.toLinearMap y.ofConv.toLinearMap (Coalgebra.comul a) :=
  Tannaka.pair_mul (toConv x.ofConv.toLinearMap) (toConv y.ofConv.toLinearMap) a

/-- An isomorphism of bialgebras induces an isomorphism of character monoids. -/
def pullback (e : H ≃ₐc[k] A) : WithConv (A →ₐ[k] k) ≃* WithConv (H →ₐ[k] k) where
  toFun χ := toConv (χ.ofConv.comp e.toAlgEquiv.toAlgHom)
  invFun χ := toConv (χ.ofConv.comp e.symm.toAlgEquiv.toAlgHom)
  left_inv χ := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    exact congrArg χ.ofConv (e.apply_symm_apply a)
  right_inv χ := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    exact congrArg χ.ofConv (e.symm_apply_apply a)
  map_mul' x y := by
    apply WithConv.ext
    apply AlgHom.toLinearMap_injective
    exact LinearMap.convMul_comp_coalgHom_distrib
      (toConv x.ofConv.toLinearMap) (toConv y.ofConv.toLinearMap) e.toCoalgEquiv.toCoalgHom

variable (k) (M : Type*) [Monoid M] [Finite M]

/-- Points of the finite monoid give characters, with their original multiplication. -/
def point : M →* WithConv ((M → k) →ₐ[k] k) where
  toFun x := toConv (Pi.evalAlgHom k (fun _ : M => k) x)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro f
    rfl
  map_mul' x y := by
    apply WithConv.ext
    apply AlgHom.ext
    intro f
    exact (comul_apply f x y).symm.trans (mul_apply
      (toConv (Pi.evalAlgHom k (fun _ : M => k) x))
      (toConv (Pi.evalAlgHom k (fun _ : M => k) y)) f).symm

@[simp] theorem point_apply (x : M) (f : M → k) : point k M x f = f x := rfl

/-- There are no other characters. Evaluation is injective and the number of
characters cannot exceed the dimension of the function algebra. -/
theorem point_bijective : Function.Bijective (point k M) := by
  have inj : Function.Injective (point k M) := by
    intro x y h
    by_contra hn
    have he := congrArg (fun χ : WithConv ((M → k) →ₐ[k] k) => χ (Pi.single x 1)) h
    simp [Ne.symm hn] at he
  apply inj.bijective_of_nat_card_le
  let := Fintype.ofFinite M
  exact card_characters_le.trans_eq (by rw [finrank_pi, Nat.card_eq_fintype_card])

/-- Recover the monoid via evaluation at its points, over an arbitrary field. -/
def pointEquiv : M ≃* WithConv ((M → k) →ₐ[k] k) :=
  MulEquiv.ofBijective (point k M) (point_bijective k M)

variable {k M}

/-- Realizing a bialgebra as functions on a finite monoid identifies the
monoid canonically with the characters of that bialgebra. -/
def recover (e : H ≃ₐc[k] (M → k)) : M ≃* WithConv (H →ₐ[k] k) :=
  (pointEquiv k M).trans (pullback e)

@[simp] theorem recover_apply (e : H ≃ₐc[k] (M → k)) (x : M) (a : H) :
    recover e x a = e a x := rfl

/-- Uniqueness in EGNO 5.9.3 works even for finite monoids, over any field. -/
def unique {N : Type*} [Monoid N] [Finite N]
    (e : H ≃ₐc[k] (M → k)) (f : H ≃ₐc[k] (N → k)) : M ≃* N :=
  (recover e).trans (recover f).symm

end CatLib.FiniteFunctions
