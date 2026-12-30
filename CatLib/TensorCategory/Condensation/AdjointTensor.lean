/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:44:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensoratorRetracts
public import CatLib.TensorCategory.Condensation.BraidedBaseChange
public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.TensorCategory.Module.AdjointRelativeTensor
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

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorFunctor Limits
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
local notation "T" => rightModuleMonad B.toMon.X
local notation "H" => laxImage R B.toMon

/-- The extra left action on a braided right module is precisely the
left action obtained by base change. -/
private def imageBimoduleIso (N : RightModules B.X) :
    braidedBimodule (R.mapMon.obj B.toMon) ((H).obj N) ≅
      Bimodule.mapObj R (braidedBimodule B.toMon N) :=
  Bimod.isoOfIso (Iso.refl _) (by
    change ((H).obj N).action.braidedLeftAction ≫ 𝟙 _ =
      _ ◁ 𝟙 _ ≫ μ R B.X N.A ≫ R.map N.action.braidedLeftAction
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp, laxImage_leftAction])
    (by simp; rfl)

/-- It suffices to check the general bimodule comparison. -/
theorem laxImageTensorator_isIso_of_bimodule (M N : RightModules B.X)
    (h : IsIso (tensorByBimodule.imageHom R (braidedBimodule B.toMon N) M)) :
    IsIso (μ (H) M N) := by
  let i := imageBimoduleIso (R := R) B N
  let e := (ModuleFunctor.forget.mapIso
    ((tensorByBimodule.representation _ _).mapIso i)).app ((H).obj M)
  let t := tensorByBimodule.imageHom R (braidedBimodule B.toMon N) M
  have eq : μ (H) M N = e.hom ≫ t := by
    apply Monad.Algebra.Hom.ext
    apply (cancel_epi (tensorQuotient ((H).obj M) ((H).obj N))).mp
    change tensorQuotient _ _ ≫ (laxImageTensorator R B M N).f =
      tensorByBimodule.π _ ((H).obj M) ≫ (tensorByBimodule.mapApp i.hom ((H).obj M)).f ≫ t.f
    rw [quotient_laxImageTensorator]
    erw [tensorByBimodule.π_mapApp_assoc, tensorByBimodule.π_imageHom R (braidedBimodule B.toMon N) M]
    change _ = _ ◁ 𝟙 _ ≫ _
    rw [whiskerLeft_id, Category.id_comp]
    rfl
  rw [eq]
  let : IsIso t := h
  infer_instance

include a in
theorem laxImageTensorator_free_isIso (X : C) (N : RightModules B.toMon.X) :
    IsIso (μ (H) ((T).free.obj (F.obj X)) N) :=
  laxImageTensorator_isIso_of_bimodule B _ _ (tensorByBimodule.imageHom_free_isIso a (braidedBimodule B.toMon N) X)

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
  let (M N : RightModules B.toMon.X) : IsIso (μ (H) M N) :=
    laxImageTensorator_isIso_of_bimodule B M N (tensorByBimodule.imageHom_isIso a (braidedBimodule B.toMon N) M)
  exact Functor.Monoidal.ofLaxMonoidal _

end CatLib.RightModules
