/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:31:09 +08:00
-/
module

public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.Frobenius.LinkingMass

/-! # Transport of the projected internal end into a diagonal block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory FusionCenter BlockMorita LocalBlock
open scoped Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory blockFusion diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Equivalences transport the universal subobject with support in E. -/
theorem transport_projection {D : Type*} [Category* D] [FusionCategory ℂ D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (E : ClosedSimpleClasses ℂ C) (B : C ≌ D) [B.functor.Monoidal] [B.functor.Linear ℂ]
    (H : C) :
    ∃ T : ClosedSimpleClasses ℂ D, (∀ R, T.property (B.functor.obj R) ↔ E.property R) ∧
      Nonempty (B.functor.obj (E.supportedPart H).obj ≅ (T.supportedPart (B.functor.obj H)).obj) := by
  let : B.functor.Additive := Functor.additive_of_preserves_binary_products _
  let G := E.property.ι ⋙ B.functor
  let ff := E.property.fullyFaithfulι.comp B.fullyFaithfulFunctor
  let T := FusionImage.classes ℂ G ff
  have ht (R : C) : T.property (B.functor.obj R) ↔ E.property R := by
    rw [show T = FusionImage.classes ℂ G ff from rfl, FusionImage.property]
    constructor
    · rintro ⟨Y,⟨e⟩⟩
      exact E.isTensor.of_iso (B.fullyFaithfulFunctor.preimageIso (X := Y.obj) e) Y.property
    exact fun h => ⟨⟨R,h⟩,⟨Iso.refl _⟩⟩
  let p := E.supportedPart H
  let t : SupportedPart T.property (B.functor.obj H) := {
    obj := B.functor.obj p.obj
    supported := (ht _).mpr p.supported
    ι := B.functor.map p.ι
    factors := by
      intro Y hy f
      let e := B.counitIso.app Y
      have h := (ht _).mp (T.isTensor.of_iso e.symm hy)
      refine ⟨e.inv ≫ B.functor.map (p.lift h (B.functor.preimage (e.hom ≫ f))), ?_⟩
      rw [Category.assoc, ← B.functor.map_comp, p.lift_ι, B.functor.map_preimage, Iso.inv_hom_id_assoc] }
  exact ⟨T,ht,⟨t.congr (T.supportedPart _) (Iso.refl _)⟩⟩

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U : A} [Simple U] {u : Retract U (𝟙_ A)}

/-- A monoidal identification of the base with the diagonal sends
the regular internal end to the ambient rectangular formula. -/
def regular_hom_image (B : C ≌ Block u u) [B.functor.Monoidal] (J : C) :
    B.functor.obj (J ⊗ Jᘁ) ≅ homObj (B.functor.obj J) (B.functor.obj J) := by
  let R := B.functor.obj J
  let d := rightDualIso (mapExactPairing B.functor J (Jᘁ : C))
    (diagonalPairing (X := R) (Y := opposite R) (HasRightDual.exact (X := R.obj)))
  exact (Functor.Monoidal.μIso B.functor J (Jᘁ : C)).symm ≪≫ whiskerLeftIso R d

end CatLib.Frobenius.Local
