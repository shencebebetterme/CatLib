/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:35:43 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistIsomorphism
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.CategoryTheory.Monoidal.Marking
public import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-! # Fiber functors with finite-dimensional codomain

The finite-dimensionality field of `IsFiberFunctor` gives a canonical
factorization through `FGModuleCat k`. Since the inclusion is fully
faithful monoidal, the isomorphism classes agree with those of §5.14.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe u

/-- A fiber functor with codomain the category of finite-dimensional vector spaces. -/
structure FiniteFiberFunctor (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] where
  F : C ⥤ FGModuleCat.{u} k
  [monoidal : F.Monoidal]
  fiber : IsFiberFunctor k (F ⋙ (ModuleCat.isFG k).ι)

namespace FiniteFiberFunctor
attribute [instance] monoidal
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C]

instance : Setoid (FiniteFiberFunctor k C) where
  r P Q := MonoidallyIsomorphic P.F Q.F
  iseqv := ⟨fun P => MonoidallyIsomorphic.refl P.F, MonoidallyIsomorphic.symm,
    MonoidallyIsomorphic.trans⟩

/-- Monoidal natural isomorphism classes, with the source held fixed. -/
abbrev Classes (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] :=
  Quotient (inferInstance : Setoid (FiniteFiberFunctor k C))

variable (P : FiniteFiberFunctor k C)

instance faithful : P.F.Faithful := by
  let := P.fiber.faithful
  exact Functor.Faithful.of_comp P.F (ModuleCat.isFG k).ι

instance linear : P.F.Linear k := by
  let := P.fiber.linear
  exact linear_of_comp_faithful k P.F (ModuleCat.isFG k).ι

instance preservesFiniteLimits : PreservesFiniteLimits P.F := by
  let := P.fiber.preservesFiniteLimits
  exact preservesFiniteLimits_of_reflects_of_preserves P.F (ModuleCat.isFG k).ι

instance preservesFiniteColimits : PreservesFiniteColimits P.F := by
  let := P.fiber.preservesFiniteColimits
  exact preservesFiniteColimits_of_reflects_of_preserves P.F (ModuleCat.isFG k).ι

instance additive : P.F.Additive := Functor.additive_of_preserves_binary_products _

/-- Pass from the finite-dimensional codomain to the ambient module category. -/
def toFiber : FiberFunctor k C where
  F := P.F ⋙ (ModuleCat.isFG k).ι
  fiber := P.fiber

theorem toFiber_rel_iff (Q : FiniteFiberFunctor k C) :
    P.toFiber ≈ Q.toFiber ↔ P ≈ Q :=
  ⟨MonoidallyIsomorphic.cancel (ModuleCat.isFG k).ι,
    fun h => MonoidallyIsomorphic.whiskerRight h (ModuleCat.isFG k).ι⟩

end FiniteFiberFunctor

namespace FiberFunctor
variable {k : Type u} [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] (P : FiberFunctor k C)

/-- Restrict the target, using precisely the finite-dimensionality of the given fibers. -/
def toFinite : FiniteFiberFunctor k C where
  F := (ModuleCat.isFG k).lift P.F P.fiber.finite
  monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := ObjectProperty.isoMk _ (εIso P.F)
    μIso X Y := ObjectProperty.isoMk _ (μIso P.F X Y)
    μIso_hom_natural_left := fun f Y => ObjectProperty.hom_ext _ (μ_natural_left P.F f Y)
    μIso_hom_natural_right := fun X f => ObjectProperty.hom_ext _ (μ_natural_right P.F X f)
    associativity := fun X Y Z => ObjectProperty.hom_ext _ (associativity P.F X Y Z)
    left_unitality := fun X => ObjectProperty.hom_ext _ (left_unitality P.F X)
    right_unitality := fun X => ObjectProperty.hom_ext _ (right_unitality P.F X) }
  fiber := P.fiber

theorem toFinite_toFiber : P.toFinite.toFiber ≈ P := by
  refine ⟨Iso.refl P.F, ?_⟩
  constructor
  · change (𝟙 _ ≫ ε P.F) ≫ 𝟙 _ = ε P.F
    simp
  · intro X Y
    change (𝟙 _ ≫ μ P.F X Y) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ P.F X Y
    simp

/-- Replacing the ambient modules by finite-dimensional modules leaves
the set of monoidal natural isomorphism classes unchanged. -/
def finiteClassesEquiv (k : Type u) [Field k] (C : Type*) [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] :
    Classes k C ≃ FiniteFiberFunctor.Classes k C where
  toFun := Quotient.map toFinite fun P Q h => (P.toFinite.toFiber_rel_iff Q.toFinite).mp
    (Setoid.trans P.toFinite_toFiber (Setoid.trans h (Setoid.symm Q.toFinite_toFiber)))
  invFun := Quotient.map FiniteFiberFunctor.toFiber fun P Q => (P.toFiber_rel_iff Q).mpr
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | _ P => exact Quotient.sound P.toFinite_toFiber
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | _ P => exact Quotient.sound ((P.toFiber.toFinite.toFiber_rel_iff P).mp P.toFiber.toFinite_toFiber)

end FiberFunctor
end CatLib
