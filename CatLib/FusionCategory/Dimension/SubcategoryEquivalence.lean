/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 12:08:06 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryEquivalence
public import CatLib.FusionCategory.Dimension.Embedding
public import CatLib.FusionCategory.EssentialImage
public import CatLib.TensorCategory.SubcategoryDimension
public import CatLib.FusionCategory.Grading.TensorSupport

/-! # FP dimensions of tensor subcategories of fusion categories

The finite tensor and fusion conventions agree. Applying a linear tensor
equivalence to a full fusion subcategory leaves this dimension unchanged.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem ClosedSimpleClasses.fpDim_comapEquivalence (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]
    (S : ClosedSimpleClasses k D) :
    (comapEquivalence k E S).fpDim = S.fpDim := by
  let j := Functor.FullyFaithful.ofFullyFaithful E.functor
  symm
  exact fpDim_eq_of_embedding _ _ E.functor j (fun i => FusionImage.simple k E.functor j i.rep)
    (fun X => (comapEquivalence_property k E S X).symm)
    (fun Z _ => ⟨E.inverse.obj Z,⟨E.counitIso.app Z⟩⟩)

/-- The finite tensor subcategory defined by a closed family of simples
has its usual fusion dimension. -/
theorem ClosedSimpleClasses.fpDimension_eq {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (S : ClosedSimpleClasses k C) :
    S.isTensor.fpDimension k = S.fpDim := by
  let := S.fusionCategory
  exact finiteTensorGlobalFPDim_eq_fusionGlobalFPDim k (C := S.Category)

end CatLib
