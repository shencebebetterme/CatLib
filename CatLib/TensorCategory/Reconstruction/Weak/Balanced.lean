/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:11:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Weak.FrobeniusSystem
public import CatLib.TensorCategory.Reconstruction.Comparison
public import CatLib.CategoryTheory.Abelian.ExternalEnd
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! # The underlying linear functor of an R-bimodule tensor functor

We use the universal property of the balanced product to allow any model
of finite bimodules. The maps μ are the balanced quotient followed by the
tensor isomorphism. Their lax coherence is exactly the ordinary coherence
on pure tensors. The splitting in EGNO Exercise 7.23.12 is constructed
from a Frobenius system below, without choosing bases of the fibers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable {k R : Type w} [Field k] [Ring R] [Algebra k R] {C : Type*} [Category* C]
    [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.LaxMonoidal]

/-- The tensorator on a pure tensor. -/
abbrev fiberMul (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] {X Y : C}
    (x : F.obj X) (y : F.obj Y) : F.obj (X ⊗ Y) :=
  (μ F X Y).hom (x ⊗ₜ[k] y)

/-- An R-bimodule refinement of a lax monoidal functor whose comparisons
exhibit the unit and balanced tensor products. Exactness, faithfulness and
finite-dimensionality are independent properties of F. -/
structure BimoduleTensor (R : Type w) [Ring R] [Algebra k R]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] where
  unit : R ≃ₗ[k] F.obj (𝟙_ C)
  one : unit 1 = (ε F).hom 1
  left : R →ₐ[k] End F
  right : Rᵐᵒᵖ →ₐ[k] End F
  commute (a b : R) : Commute (left a) (right (.op b))
  left_unit (a b : R) : ((left a).asHom.app (𝟙_ C)).hom (unit b) = unit (a * b)
  right_unit (a b : R) : ((right (.op b)).asHom.app (𝟙_ C)).hom (unit a) = unit (a * b)
  left_mul {X Y : C} (a : R) (x : F.obj X) (y : F.obj Y) :
    ((left a).asHom.app (X ⊗ Y)).hom (fiberMul F x y) =
      fiberMul F (((left a).asHom.app X).hom x) y
  right_mul {X Y : C} (a : R) (x : F.obj X) (y : F.obj Y) :
    ((right (.op a)).asHom.app (X ⊗ Y)).hom (fiberMul F x y) =
      fiberMul F x (((right (.op a)).asHom.app Y).hom y)
  balance {X Y : C} (a : R) (x : F.obj X) (y : F.obj Y) :
    fiberMul F (((right (.op a)).asHom.app X).hom x) y =
      fiberMul F x (((left a).asHom.app Y).hom y)
  surjective (X Y : C) : Function.Surjective (μ F X Y).hom
  lift {X Y : C} {V : Type w} [AddCommGroup V] [Module k V] (b : F.obj X ⊗[k] F.obj Y →ₗ[k] V)
    (balanced : ∀ (a : R) (x : F.obj X) (y : F.obj Y),
      b (((right (.op a)).asHom.app X).hom x ⊗ₜ[k] y) =
        b (x ⊗ₜ[k] ((left a).asHom.app Y).hom y)) :
    ∃ f : F.obj (X ⊗ Y) →ₗ[k] V, f.comp (μ F X Y).hom = b

namespace BimoduleTensor

variable (B : BimoduleTensor R F) (s : FrobeniusSystem k R)
    {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)

include B in
/-- It suffices to test linear maps out of the product on balanced pure tensors. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : F.obj (X ⊗ Y) →ₗ[k] V}
    (h : ∀ (x : F.obj X) (y : F.obj Y), f (fiberMul F x y) = g (fiberMul F x y)) :
    f = g := by
  have eq : f.comp (μ F X Y).hom = g.comp (μ F X Y).hom := TensorProduct.ext' h
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := B.surjective X Y v
  exact LinearMap.congr_fun eq u

/-- The idempotent cutting out the balanced tensor product on the two fibers. -/
def projector (X Y : C) : Module.End k (F.obj X ⊗[k] F.obj Y) :=
  ∑ i, TensorProduct.map ((B.right (.op (s.p i))).asHom.app X).hom
    ((B.left (s.q i)).asHom.app Y).hom

theorem projector_tmul :
    B.projector s X Y (x ⊗ₜ[k] y) =
      ∑ i, ((B.right (.op (s.p i))).asHom.app X).hom x ⊗ₜ[k]
        ((B.left (s.q i)).asHom.app Y).hom y := by
  simp only [projector, LinearMap.sum_apply, TensorProduct.map_tmul]

/-- Centrality of the Frobenius tensor makes the projection balanced. -/
theorem projector_balance (a : R) :
    B.projector s X Y (((B.right (.op a)).asHom.app X).hom x ⊗ₜ[k] y) =
    B.projector s X Y (x ⊗ₜ[k] ((B.left a).asHom.app Y).hom y) := by
  let r := (endEvaluation F X x).comp (B.right.toLinearMap.comp
    (MulOpposite.opLinearEquiv k).toLinearMap)
  let l := (endEvaluation F Y y).comp B.left.toLinearMap
  have op (b : R) : MulOpposite.opLinearEquiv k b = MulOpposite.op b := rfl
  have e := congrArg (TensorProduct.map r l) (s.central a)
  simp only [map_sum, TensorProduct.map_tmul, r, l, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearEquiv.coe_coe, op, MulOpposite.op_mul, map_mul] at e
  rw [projector_tmul, projector_tmul]
  exact e

/-- The splitting supplied by EGNO Exercise 7.23.12. -/
def split (X Y : C) : F.obj (X ⊗ Y) ⟶ F.obj X ⊗ F.obj Y :=
  ModuleCat.ofHom (B.lift (X := X) (Y := Y) (B.projector s X Y)
    (fun a x y => B.projector_balance s x y a)).choose

theorem split_mul :
    (B.split s X Y).hom (fiberMul F x y) =
      ∑ i, ((B.right (.op (s.p i))).asHom.app X).hom x ⊗ₜ[k]
        ((B.left (s.q i)).asHom.app Y).hom y := by
  rw [← projector_tmul]
  exact LinearMap.congr_fun (B.lift (B.projector s X Y)
    (fun a x y => B.projector_balance s x y a)).choose_spec (x ⊗ₜ[k] y)

theorem split_μ (X Y : C) : B.split s X Y ≫ μ F X Y = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply B.hom_ext
  intro x y
  change (μ F X Y).hom ((B.split s X Y).hom (fiberMul F x y)) = fiberMul F x y
  rw [split_mul, map_sum]
  let f := (μ F X Y).hom.comp ((TensorProduct.mk k (F.obj X) (F.obj Y) x).comp
    ((endEvaluation F Y y).comp B.left.toLinearMap))
  trans ∑ i, f (s.p i * s.q i)
  · apply Finset.sum_congr rfl
    intro i _
    refine (B.balance (s.p i) x _).trans ?_
    change _ = fiberMul F x (endEvaluation F Y y (B.left (s.p i * s.q i)))
    rw [map_mul]
    rfl
  · rw [← map_sum, s.normalized]
    change fiberMul F x (endEvaluation F Y y (B.left 1)) = _
    rw [map_one]
    rfl

end BimoduleTensor
end CatLib
