/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:27:15 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Strings
public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Extension
public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Tensor
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.RightExact
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.ExtensionMonoidal


/-! # Determination of multilinear natural transformations by scalar extension

Restriction to diagrams from the ground category is fully faithful on the
total product followed by a right exact functor preserving the scalars.
Only additivity and scalar compatibility are used on the target side.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
open CatLib.TensorNerve

/-- Arbitrary natural transformations on ground-category inputs extend
uniquely. This also covers the tensor unit in degree zero. -/
theorem pre_total (n : ℕ) (H G : ModuleObjects k K C ⥤ ModuleObjects k K D)
    [H.Additive] [G.Additive] [PreservesScalars H] [PreservesScalars G]
    [PreservesFiniteColimits H] :
    Function.Bijective (pre (Diagram.map (extension k K C) (Fin (n+1)))
      (total H (Fin (n+1))) (total G (Fin (n+1)))) := by
  induction n generalizing H G with
  | zero =>
    exact pre_equivalence (map_empty (Diagram.map (extension k K C) (Fin 1))).functor _ _
  | succ n ih =>
    apply pre_step (extension k K C) n
    apply pre_prod
    · intro X Y
      exact pre_iso_target (fixTail H X) (fixTail G Y) (restriction_bijective _ _)
    · intro X Y
      exact pre_iso_target (fixHead H X) (fixHead G Y) (ih _ _)

end CatLib.ModuleObjects.Density
