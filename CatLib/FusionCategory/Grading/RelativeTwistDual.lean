/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:49:42 +08:00
-/
module

public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Dimension.NormalizedTrace
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.TensorCategory.Pivotal.SphericalTrace
public import CatLib.TensorCategory.Pivotal.TraceIdentities
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-!
# Duality of the reversed center twist in arbitrary characteristic

The center itself need not be semisimple. We test the inverse twist
against arbitrary endomorphisms in the underlying fusion category,
using its nondegenerate quantum trace pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading.RelativeTranslation
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The twist for the center with its reversed braiding. -/
def reverseTwist (p : PivotalStructure C) : 𝟭 (Center C) ≅ 𝟭 (Center C) :=
  letI := reverseBraiding (Center C)
  (pivotalBraidingTwist (centerPivotal p)).θ

private theorem reverseTwist_trace (p : PivotalStructure C) {X Y : Center C}
    (a : ExactPairing X Y) (f : X.1 ⟶ X.1) :
    letI := reverseBraiding (Center C)
    p.leftTrace (f ≫ ((reverseTwist p).inv.app X).f) =
      a.coevaluation'.f ≫ f ▷ Y.1 ≫ (β_ X Y).hom.f ≫ a.evaluation'.f := by
  let := reverseBraiding (Center C)
  let q : ExactPairing X (Xᘁ : Center C) := inferInstance
  let e := rightDualIso a q
  have cup : a.coevaluation'.f ≫ X.1 ◁ e.hom.f = η_ X.1 (X.1ᘁ : C) :=
    congrArg Center.Hom.f (rightDualIso_coevaluation a q)
  have cap : e.hom.f ▷ X.1 ≫ ε_ X.1 (X.1ᘁ : C) = a.evaluation'.f :=
    congrArg Center.Hom.f (rightDualIso_evaluation a q)
  have ev : (drinfeldIso X).hom.f ▷ (X.1ᘁ : C) ≫ ε_ (X.1ᘁ : C) ((X.1ᘁ : C)ᘁ : C) =
      (β_ X (Xᘁ : Center C)).hom.f ≫ ε_ X.1 (X.1ᘁ : C) :=
    congrArg Center.Hom.f (drinfeldIso_evaluation X)
  have nat : X.1 ◁ e.hom.f ≫ (β_ X (Xᘁ : Center C)).hom.f =
      (β_ X Y).hom.f ≫ e.hom.f ▷ X.1 :=
    congrArg Center.Hom.f (braiding_naturality_right X e.hom)
  change η_ X.1 (X.1ᘁ : C) ≫
    ((f ≫ ((drinfeldIso X).hom.f ≫ p.iso.inv.app X.1)) ≫ p.iso.hom.app X.1) ▷ (X.1ᘁ : C) ≫
      ε_ (X.1ᘁ : C) ((X.1ᘁ : C)ᘁ : C) = _
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    comp_whiskerRight, Category.assoc, ev, ← cup, Category.assoc, whisker_exchange_assoc,
    ← Category.assoc _ (β_ X (Xᘁ : Center C)).hom.f, nat, Category.assoc, cap]

private theorem reverseTwist_trace_dual (p : PivotalStructure C) (X : Center C)
    (f : X.1 ⟶ X.1) :
    p.leftTrace (rightAdjointMate f ≫ ((reverseTwist p).inv.app (Xᘁ : Center C)).f) =
      p.leftTrace (f ≫ ((reverseTwist p).inv.app X).f) := by
  let := reverseBraiding (Center C)
  let Y := (Xᘁ : Center C)
  have n : rightAdjointMate f ▷ X.1 ≫ (β_ Y X).hom.f =
      (β_ Y X).hom.f ≫ X.1 ◁ rightAdjointMate f := by
    have he : (β_ Y X).hom.f = (X.2.β Y.1).inv :=
      congrArg Iso.inv (show (Center.forget C).mapIso (β_ Y X).symm = X.2.β Y.1 from Iso.ext rfl)
    erw [he, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (X.2.naturality (rightAdjointMate f)).symm
  erw [reverseTwist_trace p (exactPairing_swap X Y) (rightAdjointMate f),
    reverseTwist_trace p (inferInstance : ExactPairing X Y) f]
  change (η_ X.1 (X.1ᘁ : C) ≫ (β_ Y X).inv.f) ≫ rightAdjointMate f ▷ X.1 ≫
    (β_ Y X).hom.f ≫ (β_ X Y).hom.f ≫ ε_ X.1 (X.1ᘁ : C) =
    η_ X.1 (X.1ᘁ : C) ≫ f ▷ (X.1ᘁ : C) ≫ (β_ X Y).hom.f ≫ ε_ X.1 (X.1ᘁ : C)
  have eq : (β_ Y X).inv.f ≫ (β_ Y X).hom.f = 𝟙 _ :=
    congrArg Center.Hom.f (β_ Y X).inv_hom_id
  erw [← Category.assoc _ (β_ Y X).hom.f, n, Category.assoc, Category.assoc,
    ← Category.assoc (β_ Y X).inv.f, eq, Category.id_comp, coevaluation_comp_rightAdjointMate_assoc]

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (p : PivotalStructure C)

include k in
/-- The reversed twist commutes with right duality, even when the center
has zero global dimension. Only the carrier category is assumed fusion. -/
theorem reverseTwist_dual (hp : p.IsSpherical) (X : Center C) :
    rightAdjointMate ((reverseTwist p).hom.app X) =
      (reverseTwist p).hom.app (Xᘁ : Center C) := by
  let Y := (Xᘁ : Center C)
  let t := reverseTwist p
  have h : rightAdjointMate (t.inv.app X).f = (t.inv.app Y).f := by
    apply (cancel_mono (p.iso.app (X.1ᘁ : C)).hom).mp
    apply quantumDimension_ext k p.iso
    intro a
    obtain ⟨f,hf⟩ := (rightAdjointMateEquiv X.1 X.1).surjective a
    rw [rightAdjointMateEquiv_apply] at hf
    subst a
    erw [← Category.assoc, ← Category.assoc (rightAdjointMate f) (t.inv.app Y).f]
    apply congrArg (TensorCategory.unitEndEquiv C k).symm
    apply End.ext
    change p.leftTrace (rightAdjointMate f ≫ rightAdjointMate (t.inv.app X).f) =
      p.leftTrace (rightAdjointMate f ≫ (t.inv.app Y).f)
    rw [← comp_rightAdjointMate, p.isTraceSpherical_iff_trace_mate.mp
      (p.isTraceSpherical_of_isSpherical k hp)]
    exact (pivotalEndTrace_cyclic p (t.inv.app X).f f).trans
      (reverseTwist_trace_dual p X f).symm
  have invEq : rightAdjointMate (t.inv.app X) = t.inv.app Y := by
    apply Center.ext
    rw [centerRightMate_underlying]
    exact h
  apply (cancel_mono (t.inv.app Y)).mp
  erw [← invEq, ← comp_rightAdjointMate, Iso.inv_hom_id_app, rightAdjointMate_id,
    invEq, Iso.hom_inv_id_app]
  rfl

end CatLib.FusionGrading.RelativeTranslation
