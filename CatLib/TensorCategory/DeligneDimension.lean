/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:40:29 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProjectiveCovers
public import CatLib.CategoryTheory.Monoidal.UnitSections
public import CatLib.TensorCategory.Module.HopfBimoduleObject
public import CatLib.TensorCategory.RightExactTensorFunctor

/-! # FP dimension of finite Deligne tensor products

Strong monoidality makes the two sections at the unit tensor functors.
An exterior object therefore has the product of the two FP dimensions.
For the global dimension we apply this both to simples and to their
projective covers, including in the nonsemisimple case.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]

/-- In finite tensor categories every separately right exact, bilinear,
strong monoidal functor multiplies FP dimensions. -/
theorem RightExactBilinearFunctor.finiteFPDim_obj (H : RightExactBilinearFunctor k C D E)
    [H.obj.Monoidal] (X : C) (Y : D) :
    fpDim k (H.obj.obj (X,Y)) = fpDim k X * fpDim k Y := by
  have := RingCategory.simpleUnit (C := C) k
  have := RingCategory.simpleUnit (C := D) k
  have := RingCategory.simpleUnit (C := E) k
  let L := Prod.sectL C (𝟙_ D) ⋙ H.obj
  let R := Prod.sectR (𝟙_ C) D ⋙ H.obj
  let : L.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (H.property.1 _).1
  let : R.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (H.property.2 _).1
  let : L.Linear k := (H.property.1 _).2
  let : R.Linear k := (H.property.2 _).2
  let : PreservesFiniteColimits L := (H.property.1 _).1
  let : PreservesFiniteColimits R := (H.property.2 _).1
  have : IsTensorFunctor k L := isTensorFunctor_of_rightExactMonoidal k L (Simple.not_isZero _)
  have : IsTensorFunctor k R := isTensorFunctor_of_rightExactMonoidal k R (Simple.not_isZero _)
  let factor : H.obj.obj (X,Y) ≅ L.obj X ⊗ R.obj Y :=
    H.obj.mapIso ((ρ_ X).symm.prod (λ_ Y).symm) ≪≫
      (Functor.Monoidal.μIso H.obj (X, 𝟙_ D) (𝟙_ C, Y)).symm
  rw [fpDim_iso k factor, fpDim_tensor,
    (IsTensorFunctor.toQuasiTensorStructure k L).finiteFPDim_map k,
    (IsTensorFunctor.toQuasiTensorStructure k R).finiteFPDim_map k]

theorem FiniteTensorCategory.globalFPDim_eq_sum [Fintype (SimpleClass C)] :
    globalFPDim k C =
      ∑ i : SimpleClass C, fpDim k i.rep * fpDim k ((SimpleProjectiveCovers.choose k C).obj i) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  unfold globalFPDim finiteTensorGlobalFPDim SimpleProjectiveCovers.categoryFPDim
  rw [Subsingleton.elim (Fintype.ofFinite (SimpleClass C)) (inferInstance : Fintype (SimpleClass C))]
  rfl

end

namespace DeligneTensorProduct
universe l v
variable {k : Type l} [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) [T.tensor.obj.Monoidal]

include T in
/-- The global FP dimension of a Deligne tensor product of finite tensor
categories is the product of the two global FP dimensions. -/
theorem finiteGlobalFPDim :
    FiniteTensorCategory.globalFPDim k E =
      FiniteTensorCategory.globalFPDim k C * FiniteTensorCategory.globalFPDim k D := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := E) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  let := Fintype.ofFinite (SimpleClass E)
  rw [globalFPDim_eq_sum, globalFPDim_eq_sum, globalFPDim_eq_sum,
    ← Equiv.sum_comp T.exteriorSimpleEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fpDim_iso k (T.exteriorSimpleRepIso (i,j)),
    fpDim_iso k (T.exteriorProjectiveCoverIso (SimpleProjectiveCovers.choose k C)
      (SimpleProjectiveCovers.choose k D) (SimpleProjectiveCovers.choose k E) (i,j)),
    RightExactBilinearFunctor.finiteFPDim_obj, RightExactBilinearFunctor.finiteFPDim_obj]
  exact mul_mul_mul_comm _ _ _ _

end DeligneTensorProduct
end CatLib
