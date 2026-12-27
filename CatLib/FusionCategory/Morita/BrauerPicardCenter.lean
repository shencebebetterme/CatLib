/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:06:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GroupoidDual
public import CatLib.FusionCategory.Morita.BrauerPicardTensor

/-!
# The Brauer–Picard categorical group and the center

A central object acting on the left crosses a relative product from left
to right. The usual group law of braided autoequivalences instead applies
the rightmost factor first. Dualizing the transports identifies these
conventions by an equivalence of categorical groups.

See quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory MonoidalOpposite BraidedEquivalenceGroupoid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

attribute [local instance] FusionCategory.center
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- Adjunction supplies a right dual on the actual groupoid of transports. -/
@[instance_reducible] def transportPairing (F : Transports k C) :
    ExactPairing F (BraidedAut.ofLinear (BraidedAut.toLinear (mop F)).symm).unmop := by
  let E := (BraidedAut.toLinear (mop F)).equiv
  let := E.inverseMonoidal
  let G := (BraidedAut.ofLinear (BraidedAut.toLinear (mop F)).symm).unmop
  let a : 𝟙_ (Transports k C) ≅ F ⊗ G :=
    BraidedEquivalenceGroupoid.isoMk E.unitIso (inferInstanceAs E.unit.IsMonoidal)
  let b : G ⊗ F ≅ 𝟙_ (Transports k C) :=
    BraidedEquivalenceGroupoid.isoMk E.counitIso (inferInstanceAs E.counit.IsMonoidal)
  refine { coevaluation' := a.hom, evaluation' := b.hom,
           coevaluation_evaluation' := ?_, evaluation_coevaluation' := ?_ }
  · apply BraidedEquivalenceGroupoid.hom_ext
    intro X
    change E.unit.app (E.inverse.obj X) ≫ 𝟙 _ ≫ E.inverse.map (E.counit.app X) = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp,Category.id_comp]
    exact E.unit_inverse_comp X
  · apply BraidedEquivalenceGroupoid.hom_ext
    intro X
    change E.functor.map (E.unit.app X) ≫ 𝟙 _ ≫ E.counit.app (E.functor.obj X) = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp,Category.id_comp]
    exact E.functor_unit_comp X

local instance transportRigid : RightRigidCategory (Transports k C) where
  rightDual F := @HasRightDual.mk _ _ _ F _ (transportPairing k C F)

/-- Brauer–Picard transport in the right-to-left composition convention. -/
def centerEquivalence : BrauerPicard k C ≌ BraidedAut k (Center C) :=
  (transportEquivalence k C).trans (Groupoid.dualEquivalence (Transports k C))

instance centerEquivalence_monoidal : (centerEquivalence k C).functor.Monoidal :=
  inferInstanceAs (transportFunctor k C ⋙
    (Groupoid.dualEquivalence (Transports k C)).functor).Monoidal

/-- On components this is precisely the original right-to-left center action. -/
theorem centerEquivalence_cls (M : BrauerPicard k C) :
    BraidedAut.cls ((centerEquivalence k C).functor.obj M) =
      InvertibleBimoduleClass.centerAction (InvertibleBimoduleClass.of M) := by
  rw [InvertibleBimoduleClass.centerAction_of]
  change BraidedAut.cls (BraidedAut.ofLinear (BraidedAut.toLinear
    (BraidedAut.ofLinear M.property.centerEquivalence)).symm) = _
  rw [BraidedAut.cls_ofLinear,BraidedAutEquivClass.of_symm,BraidedAutEquivClass.of_symm]
  exact congrArg Inv.inv (BraidedAut.cls_ofLinear M.property.centerEquivalence)

end CatLib.BrauerPicard
