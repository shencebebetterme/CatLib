/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:18:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MatrixFunctor
public import CatLib.CategoryTheory.Linear.TensorLift
public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.ImageDecomposition
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided extension to the fusion Deligne product

The lift of a braided bilinear functor carries a braided tensor structure for the
componentwise braiding on the matrix product. First extend across pure morphisms,
then apply the extension entrywise to matrices and take biproducts in the target.
The abelian universal property identifies the result with the chosen lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Limits Functor
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C D E : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} E]
  [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- The braided structure on the abelian lift `C ⊠ D ⥤ E` uses the existing tensor
products and braidings on all three categories. -/
@[instance_reducible] def braidedLift (H : RightExactBilinearFunctor k C D E)
    [H.obj.Braided] : ((ofFusion k C D).lift H).obj.Braided := by
  let (Y : D) : (Prod.sectL C Y ⋙ H.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (H.property.1 Y).1
  let (Y : D) : (Prod.sectL C Y ⋙ H.obj).Linear k := (H.property.1 Y).2
  let (X : C) : (Prod.sectR X D ⋙ H.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (H.property.2 X).1
  let (X : C) : (Prod.sectR X D ⋙ H.obj).Linear k := (H.property.2 X).2
  let (X : FusionProduct k C D) : Projective X := FusionCategory.projective k X
  let T := ofFusion k C D
  let U := LinearTensorProduct.lift k H.obj
  let e : LinearBraidedEquivalence k E (Mat_ E) :=
    { equiv := (Mat_.equivalenceSelfOfHasFiniteBiproducts E).symm
      braided := inferInstanceAs (Mat_.embedding E).Braided
      additive := inferInstanceAs (Mat_.embedding E).Additive
      linear := inferInstanceAs ((Mat_.embedding E).Linear k) }
  let V := U.mapMat_ ⋙ e.symm.equiv.functor
  let V' : RightExactLinearFunctor k (FusionProduct k C D) E :=
    ⟨V, (exact_of_all_projective V).2, inferInstanceAs (V.Linear k)⟩
  have h : T.tensor.obj ⋙ V ≅ H.obj :=
    isoWhiskerRight (ofFusionExteriorIso k C D) V ≪≫
      isoWhiskerLeft (LinearTensorProduct.exterior k C D ⋙ U) (Mat_.embeddingLiftIso (𝟭 E)) ≪≫
      LinearTensorProduct.exteriorLiftIso k H.obj
  let i : V'.obj ≅ (T.lift H).obj := (rightExactLinear k (FusionProduct k C D) E).ι.mapIso
    (T.isoLift H V' (ObjectProperty.isoMk _ h))
  letI : V'.obj.Braided := inferInstanceAs V.Braided
  letI : (T.lift H).obj.Monoidal := Functor.Monoidal.transport i
  letI : i.hom.IsMonoidal := Functor.Monoidal.natTransIsMonoidal_of_transport i
  exact { (inferInstance : (T.lift H).obj.Monoidal) with
    braided := (Functor.LaxBraided.ofNatIso i).braided }

end CatLib.DeligneTensorProduct

namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D] [BraidedFusionCategory k E]
    (F : C ⥤ E) [F.Additive] [F.Linear k] [F.Braided]
    (G : D ⥤ E) [G.Additive] [G.Linear k] [G.Braided]

/-- The multiplication equivalence for complementary images uses the componentwise
braiding on `C ⊠ D`. Only the first image needs to be nondegenerate. -/
def braidedEquivalence (ff : F.FullyFaithful) (gg : G.FullyFaithful)
    (test : ∀ W, G.essImage W ↔ ∀ X, Centralizes (F.obj X) W) (nd : IsMugerNondegenerate C) :
    LinearBraidedEquivalence k (FusionProduct k C D) E := by
  let T := ofFusion k C D
  let H := pairBilinear k F G
  letI : H.obj.Braided := pairBraided F G
    (fun x y => (test (G.obj y)).mp ⟨y,⟨Iso.refl _⟩⟩ x)
  letI : (T.lift H).obj.IsEquivalence := isEquivalence_pairLift k F G ff gg test nd T
  exact { equiv := (T.lift H).obj.asEquivalence
          braided := braidedLift H
          additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift H).property.1
          linear := (T.lift H).property.2 }

end CatLib.FusionImage
