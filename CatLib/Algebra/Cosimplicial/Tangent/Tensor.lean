/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:32:14 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.AlgebraIso
public import Mathlib.RingTheory.TensorProduct.Maps


/-! # Tensoring the cosimplicial algebra with a fixed coefficient algebra

The two factors may lie in different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

open scoped TensorProduct
variable (B : Type v) [Ring B] [Algebra R B] (E : CosimplicialObject (AlgCat.{u} R))

/-- Tensoring all degrees with the same algebra over the base. -/
def tensor : CosimplicialObject (AlgCat.{max u v} R) where
  obj I := AlgCat.of R (B ⊗[R] E.obj I)
  map f := AlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R B) (E.map f).hom)
  map_id I := AlgCat.hom_ext _ (AlgHom.ext fun a => by
    rw [E.map_id]
    induction a using TensorProduct.inductionOn with
    | tmul b x => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy])
  map_comp f g := AlgCat.hom_ext _ (AlgHom.ext fun a => by
    rw [E.map_comp]
    induction a using TensorProduct.inductionOn with
    | tmul b x => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy])

theorem tensor_tmul {I J : SimplexCategory} (f : I ⟶ J) (b : B) (x : E.obj I) :
    (tensor B E).map f (b ⊗ₜ[R] x) = b ⊗ₜ[R] E.map f x := rfl

variable {E} {T : CosimplicialObject (AlgCat.{w} R)}

/-- Tensor an algebra equivalence in every degree. -/
def AlgebraIso.tensor (e : AlgebraIso E T) : AlgebraIso (tensor B E) (tensor B T) where
  app I := Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[R] B) (e.app I)
  natural {I J} f x := by
    change B ⊗[R] E.obj I at x
    induction x using TensorProduct.inductionOn with
    | tmul b x => exact congrArg (b ⊗ₜ[R] ·) (e.natural f x)
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Composition across the universes of the individual cochain algebras. -/
def AlgebraIso.trans {U : CosimplicialObject (AlgCat.{v} R)} (e : AlgebraIso E T)
    (f : AlgebraIso T U) : AlgebraIso E U where
  app I := (e.app I).trans (f.app I)
  natural a x := (f.natural a _).trans (congrArg (f.app _) (e.natural a x))

end CatLib.Cosimplicial.Tangent
