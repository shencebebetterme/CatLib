/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:51:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensoratorRetracts
public import CatLib.TensorCategory.ExactSequence.Central.UnitComparison

/-! # The tensor comparison on induced modules

The choice of crossing only enters in constructing the tensor product of
right modules and descending the adjoint tensorator. Its invertibility on
free objects follows from the projection formula for any such construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
    [RightRigidCategory C] {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "K" => modules a
local notation "T" => rightModuleMonad (A)
local notation "U" => Monad.forget (T)

/-- The projection formula inverts any descended tensorator on free modules. -/
theorem isIso_tensorator_of_quotient [MonoidalCategory (RightModules (A))]
    [(U).LaxMonoidal] (X : C) (Y : D)
    (f : (K).obj (F.obj X) ⊗ (K).obj Y ⟶ (K).obj (F.obj X ⊗ Y))
    (free : IsIso ((T).η.app X ▷ ((K).obj Y).A ≫ μ (U) ((T).free.obj X) ((K).obj Y)))
    (quot : μ (U) ((K).obj (F.obj X)) ((K).obj Y) ≫ f.f = productMap a (F.obj X) Y) :
    IsIso f := by
  refine isIso_of_tensor_generators (U) f (freeIso a X) ((T).η.app X) free ?_
  erw [freeIso_unit, quot, productMap_unit]
  infer_instance

/-- When the counits split, checking the comparison on free objects suffices. -/
@[instance_reducible] def monoidalOfSplitCounit [MonoidalCategory (RightModules (A))]
    [(K).LaxMonoidal] [IsIso (ε (K))]
    [∀ Y, IsSplitEpi (a.counit.app Y)]
    (iso : ∀ X Y, IsIso (μ (K) (F.obj X) Y)) : (K).Monoidal :=
  monoidalOfRetracts (K) F.obj (fun Y =>
    ⟨R.obj Y, ⟨⟨section_ (a.counit.app Y), a.counit.app Y, IsSplitEpi.id _⟩⟩⟩) iso

end CatLib.TensorFunctor
