/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:06:56 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.DeligneEquivalence
public import CatLib.TensorCategory.Deligne.FPDimension
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Frobenius–Perron dimensions of Deligne products

In a fusion model of the Deligne product the exterior functor is strong monoidal
for componentwise tensor on pairs. Its two slices at the tensor units preserve
FP dimension. The classification of simple objects gives the global formula.
See EGNO, *Tensor Categories*, §§4.5–4.6 and 6.1.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Functor MonoidalCategory
namespace CatLib

variable (k : Type*) [Field k] {C D P : Type*} [Category* C] [Category* D]
  [Category* P] [FusionCategory k C] [FusionCategory k D] [FusionCategory k P]

/-- A separately right-exact bilinear strong monoidal functor multiplies the
FP dimensions of its arguments. This also applies to tensor multiplication
of commuting fusion subcategories. -/
theorem RightExactBilinearFunctor.fpDim_obj (H : RightExactBilinearFunctor k C D P)
    [H.obj.Monoidal] (X : C) (Y : D) :
    fusionFPDim k (H.obj.obj (X, Y)) = fusionFPDim k X * fusionFPDim k Y := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  let := AdmitsFusion.ofExisting k P
  let : (TensorCategory.fstFunctor H.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (H.property.1 _).1
  let : (TensorCategory.sndFunctor H.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (H.property.2 _).1
  exact TensorCategory.FPdim_map_prod_of_additive k k k H.obj X Y

namespace DeligneTensorProduct
universe u

/-- The universal exterior functor satisfies the pure-pair criterion. -/
theorem isDeligneProduct_of_multifusion {k : Type u} [Field k] [IsAlgClosed k]
    {C D P : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} P]
    [MultifusionCategory k C] [MultifusionCategory k D] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C D P) :
    TensorCategory.IsDeligneProduct k T.tensor.obj :=
  (T.isDeligneProduct_iff_isEquivalence_lift_of_multifusion T.tensor).mpr
    (inferInstanceAs (T.comparison T).functor.IsEquivalence)

variable {K : Type u} [Field K] [IsAlgClosed K] {E F Q : Type (u+1)}
  [Category.{u} E] [Category.{u} F] [Category.{u} Q]
  [FusionCategory K E] [FusionCategory K F] [FusionCategory K Q]

/-- The global FP dimension of a fusion Deligne product is the product of the
global FP dimensions of its factors. -/
theorem globalFPDim (T : DeligneTensorProduct.{u,u+1} K E F Q) [T.tensor.obj.Monoidal] :
    fusionGlobalFPDim (C := Q) K = fusionGlobalFPDim (C := E) K * fusionGlobalFPDim (C := F) K := by
  let := AdmitsFusion.ofExisting K E
  let := AdmitsFusion.ofExisting K F
  let := AdmitsFusion.ofExisting K Q
  exact T.isDeligneProduct_of_multifusion.FPdimCat_eq_mul

end DeligneTensorProduct
end CatLib
