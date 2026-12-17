/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:34:26 +08:00
-/
import CatLib.TensorCategory.Reconstruction.Quasi.UniquenessNormalized

/-! EGNO 5.12.8 over an arbitrary field, with only EGNO left duals. -/
open CategoryTheory MonoidalCategory CatLib
universe w
variable {k : Type w} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [MonoidalPreadditive C] [RingCategory k C]
    [RightRigidCategory C] {F G : C ⥤ ModuleCat.{w} k}
    (J : QuasiFiberStructure k F) (K : QuasiFiberStructure k G)

include J in
example [Fintype (SimpleClass C)] (X : C) :
    (Module.finrank k (F.obj X) : ℝ) =
      (GrothendieckRing.compositionPositiveBasis k).fpDim (GrothendieckRing.of X) :=
  J.finrank_eq_fpDim X

include J K in
example [Finite (SimpleClass C)] (X : C) :
    Module.finrank k (F.obj X) = Module.finrank k (G.obj X) :=
  J.finrank_eq K X

variable [FiniteAbelianCategory k C]

include J K in
example : Nonempty (F ≅ G) := J.nonempty_iso K

example (hJ : J.IsNormalized) (hK : K.IsNormalized) :
    ∃ (e : F ≅ G) (β : F.prod F ⋙ tensor (ModuleCat k) ≅ F.prod F ⋙ tensor (ModuleCat k)),
      J.unitIso.hom ≫ e.hom.app (𝟙_ C) = K.unitIso.hom ∧
      (∀ X, β.hom.app (𝟙_ C, X) = 𝟙 (F.obj (𝟙_ C) ⊗ F.obj X)) ∧
      (∀ X, β.hom.app (X, 𝟙_ C) = 𝟙 (F.obj X ⊗ F.obj (𝟙_ C))) ∧
      ∀ X Y : C, β.hom.app (X, Y) ≫ J.tensorIso.hom.app (X, Y) ≫ e.hom.app (X ⊗ Y) =
        (e.hom.app X ⊗ₘ e.hom.app Y) ≫ K.tensorIso.hom.app (X, Y) :=
  J.unique_up_to_normalized_twist K hJ hK

#print axioms CatLib.QuasiFiberStructure.dimensionCharacter
#print axioms CatLib.QuasiFiberStructure.finrank_eq_fpDim
#print axioms CatLib.QuasiFiberStructure.finrank_eq
#print axioms CatLib.QuasiFiberStructure.nonempty_iso
#print axioms CatLib.QuasiFiberStructure.matchUnit_unit
#print axioms CatLib.QuasiFiberStructure.comparisonTwist_tensor
#print axioms CatLib.QuasiFiberStructure.unique_up_to_twist
#print axioms CatLib.QuasiFiberStructure.pullback_isNormalized
#print axioms CatLib.QuasiFiberStructure.twist_app_unit_left
#print axioms CatLib.QuasiFiberStructure.twist_app_unit_right
#print axioms CatLib.QuasiFiberStructure.unique_up_to_normalized_twist
