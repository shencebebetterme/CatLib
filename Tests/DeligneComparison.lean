/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:50:15 +08:00
-/
import CatLib.TensorCategory.Deligne.Retracts
import CatLib.TensorCategory.Deligne.Ribbon

/-! Check the matrix functor independently of semisimplicity and fusion hypotheses. -/
open CategoryTheory Limits CatLib CatLib.DeligneTensorProduct
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] productBraiding

section Linear
variable (k : Type*) [Field k] {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k C] [Linear k D]
    (F : A ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

example [F.Full] [G.Full] : (matrixMap k F G).Full := inferInstance

example [F.Faithful] [G.Faithful] : (matrixMap k F G).Faithful := inferInstance

example [HasFiniteBiproducts A] [HasFiniteBiproducts B]
    [IsIdempotentComplete A] [IsIdempotentComplete B] [h : (matrixMap k F G).IsEquivalence]
    {X : A} {Y : B} (hx : 𝟙 X ≠ 0) (hy : 𝟙 Y ≠ 0) : F.IsEquivalence ∧ G.IsEquivalence :=
  (matrixMap_isEquivalence_iff k F G hx hy).mp h

end Linear

section Tensor
variable (k : Type*) [CommRing k] {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive C] [Preadditive D]
    [Linear k A] [Linear k B] [Linear k C] [Linear k D]
    (F : A ⥤ C) (G : B ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive A] [MonoidalPreadditive B]
    [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear k A] [MonoidalLinear k B] [MonoidalLinear k C] [MonoidalLinear k D]

example [F.Monoidal] [G.Monoidal] : (matrixMapIso k F G).hom.IsMonoidal := inferInstance

example [BraidedCategory A] [BraidedCategory B] [BraidedCategory C] [BraidedCategory D]
    [F.Braided] [G.Braided] : (matrixMap k F G).Braided := inferInstance

end Tensor

section Ribbon
universe v w
variable {k : Type*} [Field k]
    {A B : Type*} [Category.{v} A] [Category.{v} B]
    [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]
    [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalPreadditive A] [MonoidalPreadditive B] [MonoidalLinear k A] [MonoidalLinear k B]
    [RigidCategory A] [RigidCategory B] [BraidedCategory A] [BraidedCategory B]
    {r : RibbonStructure A} {s : RibbonStructure B}
    {C D : Type*} [Category.{w} C] [Category.{w} D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D]
    [RigidCategory C] [RigidCategory D] [BraidedCategory C] [BraidedCategory D]
    {t : RibbonStructure C} {u : RibbonStructure D}

example (h : RibbonStructure.EquivalentOver k r t) (g : RibbonStructure.EquivalentOver k s u) :
    RibbonStructure.EquivalentOver k (productRibbon k r s) (productRibbon k t u) :=
  ribbonCongr h g

end Ribbon

#print axioms CatLib.DeligneTensorProduct.matrixMap_isEquivalence_iff
#print axioms CatLib.DeligneTensorProduct.matrixMap_retracts_iff
#print axioms CatLib.DeligneTensorProduct.ribbonCongr
#print axioms CatLib.TensorCategory.IsDeligneProduct.preservesTwist_iff
