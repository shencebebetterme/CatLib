/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:31:20 +08:00
-/
module

public import CatLib.TensorCategory.DeligneMultiplication
public import CatLib.CategoryTheory.Abelian.DeligneTriple

/-! # Associativity of Deligne multiplication (EGNO 4.6.1)

The two bracketings are trilinear. On exterior triples their comparison
is induced by the pair of original associators, so it extends uniquely to
a natural isomorphism on arbitrary triples.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Functor MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v

variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,u} k C D P)
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MultiringCategory k D]

local notation "J" => T.tensor.obj
local notation "M" => T.multiplication
local notation "μ" => T.multiplicationIso


theorem leftAssociated_trilinear :
    IsRightExactTrilinear (k := k) (bifunctorComp₁₂ (M) (M)) := by
  have h := T.multiplication_bilinear
  refine ⟨fun x => ⟨fun y => h.1 _, fun z => ?_⟩, fun y z => ?_⟩
  · exact rightExactLinear_comp k P (F := (M).obj x) (G := (M).flip.obj z) (h.1 x) (h.2 z)
  · exact rightExactLinear_comp k P (F := (M).flip.obj y) (G := (M).flip.obj z) (h.2 y) (h.2 z)

theorem rightAssociated_trilinear :
    IsRightExactTrilinear (k := k) (bifunctorComp₂₃ (M) (M)) := by
  have h := T.multiplication_bilinear
  refine ⟨fun x => ⟨fun y => ?_, fun z => ?_⟩, fun y z => h.2 _⟩
  · exact rightExactLinear_comp k P (F := (M).obj y) (G := (M).obj x) (h.1 y) (h.1 x)
  · exact rightExactLinear_comp k P (F := (M).flip.obj z) (G := (M).obj x) (h.2 z) (h.1 x)

/-- Factorwise associator conjugated by the tensor comparisons on exterior products. -/
def pureAssociator :
    T.restrict₃ (bifunctorComp₁₂ (M) (M)) ≅ T.restrict₃ (bifunctorComp₂₃ (M) (M)) :=
  (bifunctorComp₁₂Functor.mapIso (μ)).app ((M) ⋙ (whiskeringLeft _ _ _).obj (J)) ≪≫
    (bifunctorComp₁₂Functor.obj (curriedTensor (C × D))).mapIso (μ) ≪≫
    (postcompose₃.obj (J)).mapIso (curriedAssociatorNatIso (C × D)) ≪≫
    ((bifunctorComp₂₃Functor.mapIso (μ)).app (curriedTensor (C × D))).symm ≪≫
    ((bifunctorComp₂₃Functor.obj ((J) ⋙ M)).mapIso (μ)).symm

/-- The product associator on arbitrary objects. -/
def productAssociator : bifunctorComp₁₂ (M) (M) ≅ bifunctorComp₂₃ (M) (M) :=
  T.extend₃Iso T.leftAssociated_trilinear T.rightAssociated_trilinear T.pureAssociator

/-- The two paths in the associativity diagram for exterior multiplication agree. -/
@[reassoc] theorem productAssociator_hom (X Y Z : C × D) :
    ((T.productAssociator.hom.app ((J).obj X)).app ((J).obj Y)).app ((J).obj Z) ≫
      ((M).obj ((J).obj X)).map (((μ).hom.app Y).app Z) ≫ ((μ).hom.app X).app (Y ⊗ Z) =
    ((M).flip.obj ((J).obj Z)).map (((μ).hom.app X).app Y) ≫
      ((μ).hom.app (X ⊗ Y)).app Z ≫ (J).map (α_ X Y Z).hom := by
  have eq := T.extend₃Hom_app T.leftAssociated_trilinear T.rightAssociated_trilinear
    T.pureAssociator.hom X Y Z
  change ((T.productAssociator.hom.app _).app _).app _ =
    ((M).flip.obj ((J).obj Z)).map (((μ).hom.app X).app Y) ≫
      ((μ).hom.app (X ⊗ Y)).app Z ≫ (J).map (α_ X Y Z).hom ≫
      ((μ).inv.app X).app (Y ⊗ Z) ≫ ((M).obj ((J).obj X)).map (((μ).inv.app Y).app Z) at eq
  rw [eq]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_app]
  erw [((M).obj ((J).obj X)).map_id, Category.id_comp, Iso.inv_hom_id_app_app, Category.comp_id]

end CatLib.DeligneTensorProduct
