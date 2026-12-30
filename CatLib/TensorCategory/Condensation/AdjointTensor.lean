/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:44:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensoratorRetracts
public import CatLib.TensorCategory.Condensation.BraidedBaseChange
public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.TensorCategory.Module.AdjointImage
public import CatLib.TensorCategory.Condensation.TensorRightExact

/-! # The right-adjoint image respects tensor products of modules

Generation by free modules reduces the comparison for balanced tensor
products to the projection formula. For a separable algebra this uses
retracts. For any commutative algebra we use coequalizers preserved by
the right adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules

open AdjunctionRetracts CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorFunctor Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} [R.LaxBraided] (a : F ⊣ R)
  [a.IsMonoidal] [ProjectionFormula a] (B : CommMon D)

local instance adjointTensorComm : IsCommMonObj B.toMon.X := B.comm
local instance adjointTensorImageComm : IsCommMonObj (R.mapMon.obj B.toMon).X := (R.mapCommMon.obj B).comm

local notation "A" => Mon.X (R.mapMon.obj B.toMon)
local notation "S" => rightModuleMonad (A)
local notation "T" => rightModuleMonad B.toMon.X
local notation "H" => laxImage R B.toMon
local notation "U" => Monad.forget (S)

include a in
theorem laxImageTensorator_free_isIso (X : C) (N : RightModules B.toMon.X) :
    IsIso (μ (H) ((T).free.obj (F.obj X)) N) := by
  let := freeComparison_isIso a B.toMon X
  let g := asIso (freeComparison (H) (S).adj (a.comp (T).adj) X)
  refine isIso_of_tensor_generators (U) _ g ((S).adj.unit.app X) ?_ ?_
  · have p := ((U).mapIso (freeTensorIso (A) X ((H).obj N))).isIso_hom
    change IsIso (freeTensorIso (A) X ((H).obj N)).hom.f at p
    rw [freeTensorIso_hom] at p
    rw [forget_tensorator, Monad.adj_unit]
    exact p
  · dsimp only [g, asIso_hom]
    erw [freeComparison_unit, Adjunction.comp_unit_app, Monad.adj_unit, forget_tensorator]
    erw [quotient_laxImageTensorator R B, comp_whiskerRight, Category.assoc,
      μ_natural_left_assoc, ← R.map_comp, ← Category.assoc, ← MonoidalEM.left_eq]
    have e := ((T).forget.mapIso (freeTensorIso B.toMon.X (F.obj X) N)).isIso_hom
    change IsIso (freeTensorIso B.toMon.X (F.obj X) N).hom.f at e
    rw [freeTensorIso_hom] at e
    infer_instance

/-- The canonical tensor constraints on the right-adjoint images of
modules are invertible if image objects generate up to retracts. -/
@[instance_reducible] def laxImageMonoidalOfAdjoint
    (dense : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X)))
    (sep : IsSeparableAlgebraObject B.toMon.X) : (H).Monoidal := by
  letI : IsIso (ε (H)) := (imageUnitIso R B).isIso_hom
  exact monoidalOfRetracts (H) (fun X => (T).free.obj (F.obj X))
    (exists_retract_free_image B.toMon dense sep) (laxImageTensorator_free_isIso a B)

/-- Balanced tensor product by a module preserves coequalizers even when
the algebra is not separable. -/
theorem tensorRight_preservesCoequalizers {Z : C} [MonObj Z] [IsCommMonObj Z]
    (N : RightModules Z) : PreservesColimitsOfShape WalkingParallelPair (tensorRight N) := by
  let : PreservesColimitsOfShape WalkingParallelPair ((rightModuleMonad Z) : C ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight Z))
  let : PreservesColimitsOfShape WalkingParallelPair (tensorRight N ⋙ (rightModuleMonad Z).forget) :=
    preservesCoequalizers_tensorRight (𝟭 (RightModules Z)) N
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (rightModuleMonad Z).forget

/-- For arbitrary commutative algebras, the canonical tensor comparison is invertible
if the right adjoint preserves and reflects coequalizers. -/
@[instance_reducible] def laxImageMonoidalOfPreservesCoequalizers
    [PreservesColimitsOfShape WalkingParallelPair R]
    [ReflectsColimitsOfShape WalkingParallelPair R] : (H).Monoidal := by
  letI : IsIso (ε (H)) := (imageUnitIso R B).isIso_hom
  letI := preservesColimitsOfShape_laxImage (R := R) B.toMon WalkingParallelPair
  let : PreservesColimitsOfShape WalkingParallelPair ((T) : D ⥤ D) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight B.toMon.X))
  let : ReflectsColimitsOfShape WalkingParallelPair ((T).forget ⋙ R) := inferInstance
  letI (M N : RightModules B.toMon.X) : IsIso (μ (H) M N) := by
    let := tensorRight_preservesCoequalizers N
    let := tensorRight_preservesCoequalizers ((H).obj N)
    exact MonadAlgebras.isIso_app_of_free (a.comp (T).adj) (tensoratorRight (H) N)
      (fun X => laxImageTensorator_free_isIso a B X N) M
  exact Functor.Monoidal.ofLaxMonoidal _

end CatLib.RightModules
