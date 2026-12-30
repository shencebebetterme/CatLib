/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:56:41 +08:00
-/
module

import CatLib.TensorCategory.Module.BimoduleRightLinear
import CatLib.TensorCategory.Module.RightExactBimodule
import CatLib.CategoryTheory.Abelian.FiniteModules.VectAction

/-! # Middle associators in the regular action, vector spaces and functor categories -/

namespace Tests.BimoduleMiddle
open CategoryTheory MonoidalCategory CatLib
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
  [MonoidalCategory C] [MonoidalCategory D]

example (X Y Z : C) : BimoduleCategory.middleAssocIso X Y Z = α_ X Y Z := by
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  rfl

section
variable [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction D N]
  [BimoduleCategory C D M] [BimoduleCategory C D N]
  {k : Type*} [Field k]

example [Preadditive M] [Preadditive N] [Linear k M] [Linear k N]
    (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D]
    (a : IsRightExactLinear k F)
    (h : ∀ (X : C) (m : M) (Y : D),
      F.map (BimoduleCategory.middleAssocIso X m Y).hom ≫ δₗ F X (m ⊙ᵣ Y) ≫
        (X ⊴ₗ δᵣ F m Y) =
      δᵣ F (X ⊙ₗ m) Y ≫ (δₗ F X m ⊵ᵣ Y) ≫
        (BimoduleCategory.middleAssocIso X (F.obj m) Y).hom) :
    IsRightExactLinear k (BimoduleFunctor.ofRightLinear F h).toFunctor := a

example [Abelian M] [Abelian N] [Linear k M] [Linear k N]
    (F : BimoduleFunctor C D M N) (a : IsRightExactLinear k F.toFunctor) :
    RightExactBimoduleFunctor k C D M N :=
  ⟨F, (rightExactLinear_iff k).mpr a⟩

end

section
open FiniteModules
universe w
attribute [local instance] vectRightAction vectLeftAction vectBimoduleCategory

example {k A : Type w} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    (V W : FGModuleCat.{w} k) (X : FGModuleCat.{w} A) :
    BimoduleCategory.middleAssocIso V X W = actSwapIso k X V W := by
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  rfl

end

#print axioms CatLib.ModuleLineator.ofRightTensorHom
#print axioms CatLib.BimoduleCategory.ofMiddleAssoc
#print axioms CatLib.BimoduleCategory.ofMiddleAssoc_middleAssocIso
#print axioms CatLib.BimoduleFunctor.middle_iff
#print axioms CatLib.BimoduleFunctor.ofRightLinear_middle
#print axioms CatLib.FiniteModules.vectBimoduleCategory

end Tests.BimoduleMiddle
