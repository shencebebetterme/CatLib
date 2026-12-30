/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:18:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CompletedBraided
public import CatLib.FusionCategory.Deligne.TensorExtension
public import CatLib.FusionCategory.ImageDecomposition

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
  let := AdditiveEnvelope.liftBraided H.isBilinear.lift
  let i := matrixLiftIso H
  letI : ((ofFusion k C D).lift H).obj.Monoidal := Functor.Monoidal.transport i
  letI : i.hom.IsMonoidal := Functor.Monoidal.natTransIsMonoidal_of_transport i
  exact { (inferInstance : ((ofFusion k C D).lift H).obj.Monoidal) with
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
