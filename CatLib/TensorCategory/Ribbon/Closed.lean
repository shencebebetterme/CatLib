/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:32:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual
public import CatLib.CategoryTheory.Monoidal.Duality.TensorMates
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism
public import CatLib.FusionCategory.Center.Trace
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-! # The objects on which a balanced twist respects duals

The condition is equality of two natural endomorphisms of the identity.
It passes to subquotients and to all existing limits and colimits. The
balance identity also makes it stable under tensor products, using the
reversed tensor pairing to compute the mate of the double crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidingTwist
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  (t : BraidingTwist C)

/-- The full subcategory on which the balanced twist is compatible with duals. -/
def ribbonObjects : ObjectProperty C :=
  fun X => (t.θ.hom.app X)ᘁ = t.θ.hom.app (Xᘁ : C)

theorem isRibbon_iff : t.IsRibbon ↔ ∀ X, t.ribbonObjects X := Iff.rfl

/-- Transpose the component on the dual back to the original object. -/
def dualComponent (X : C) : X ⟶ X :=
  (rightAdjointMateEquiv X X).symm (t.θ.hom.app (Xᘁ : C))

theorem dualComponent_mate (X : C) :
    (t.dualComponent X)ᘁ = t.θ.hom.app (Xᘁ : C) := by
  rw [dualComponent, ← rightAdjointMateEquiv_apply, Equiv.apply_symm_apply]

theorem dualComponent_natural {X Y : C} (f : X ⟶ Y) :
    f ≫ t.dualComponent Y = t.dualComponent X ≫ f := by
  apply (rightAdjointMateEquiv X Y).injective
  simp only [rightAdjointMateEquiv_apply, comp_rightAdjointMate, dualComponent_mate]
  exact (t.θ.hom.naturality (fᘁ)).symm

theorem ribbonObjects_iff (X : C) : t.ribbonObjects X ↔ t.θ.hom.app X = t.dualComponent X := by
  rw [← (rightAdjointMateEquiv X X).injective.eq_iff, rightAdjointMateEquiv_apply,
    rightAdjointMateEquiv_apply, dualComponent_mate]
  rfl

omit [RigidCategory C] in
private theorem natural {X Y : C} (f : X ⟶ Y) :
    f ≫ t.θ.hom.app Y = t.θ.hom.app X ≫ f := t.θ.hom.naturality f

instance : t.ribbonObjects.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    rw [ribbonObjects_iff, ← cancel_mono f, ← t.natural, (t.ribbonObjects_iff Y).mp h]
    exact t.dualComponent_natural f

instance : t.ribbonObjects.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    rw [ribbonObjects_iff, ← cancel_epi f, t.natural, t.dualComponent_natural,
      (t.ribbonObjects_iff X).mp h]

instance : t.ribbonObjects.IsStableUnderRetracts where
  of_retract r h := t.ribbonObjects.prop_of_mono r.i h

instance (J : Type*) [Category* J] : t.ribbonObjects.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    rw [ribbonObjects_iff]
    apply p.isLimit.hom_ext
    intro j
    rw [← t.natural, (t.ribbonObjects_iff _).mp (p.prop_diag_obj j)]
    exact t.dualComponent_natural (p.π.app j)

instance (J : Type*) [Category* J] : t.ribbonObjects.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    rw [ribbonObjects_iff]
    apply p.isColimit.hom_ext
    intro j
    rw [t.natural, t.dualComponent_natural, (t.ribbonObjects_iff _).mp (p.prop_diag_obj j)]

instance : t.ribbonObjects.IsClosedUnderFiniteProducts where
instance : t.ribbonObjects.IsClosedUnderFiniteCoproducts where

instance [HasZeroObject C] : t.ribbonObjects.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (t.ribbonObjects_iff _).mpr ((isZero_zero C).eq_of_src _ _)⟩

theorem ribbonObjects_biproduct [HasZeroMorphisms C] {I : Type*}
    {V : I → C} [HasBiproduct V] (h : ∀ i, t.ribbonObjects (V i)) :
    t.ribbonObjects (⨁ V) :=
  t.ribbonObjects.prop_of_isLimit (biproduct.isLimit V) (fun i => h i.as)

theorem ribbonObjects_biprod [HasZeroMorphisms C] {X Y : C} [HasBinaryBiproduct X Y]
    (hX : t.ribbonObjects X) (hY : t.ribbonObjects Y) : t.ribbonObjects (X ⊞ Y) :=
  t.ribbonObjects.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY

/-- Dual compatibility is independent of the right pairing used to test it. -/
theorem ribbonObjects_iff_pairing {X : C} (p : HasRightDual X) :
    t.ribbonObjects X ↔
      @rightAdjointMate C _ _ X X p p (t.θ.hom.app X) = t.θ.hom.app p.rightDual := by
  let q := RightRigidCategory.rightDual X
  let e := rightDualIso q.exact p.exact
  change @rightAdjointMate C _ _ X X q q (t.θ.hom.app X) = t.θ.hom.app q.rightDual ↔ _
  rw [← cancel_mono e.hom, ← cancel_epi e.hom, rightMate_with_pairings q p q p,
    ← t.natural e.hom]

theorem ribbonObjects_unit : t.ribbonObjects (𝟙_ C) := by
  rw [t.ribbonObjects_iff_pairing hasRightDualUnit]
  change _ = t.θ.hom.app (𝟙_ C)
  rw [twist_tensorUnit]
  exact @rightAdjointMate_id C _ _ _ hasRightDualUnit

theorem ribbonObjects_tensor {X Y : C} (hX : t.ribbonObjects X) (hY : t.ribbonObjects Y) :
    t.ribbonObjects (X ⊗ Y) := by
  let p : HasRightDual (X ⊗ Y) := hasRightDualTensor
  let q : HasRightDual (Y ⊗ X) := hasRightDualTensor
  have h₁ : @rightAdjointMate C _ _ _ _ p q (β_ X Y).hom = (β_ (Xᘁ : C) (Yᘁ : C)).hom :=
    exactPairing_mate_braiding
  have h₂ : @rightAdjointMate C _ _ _ _ q p (β_ Y X).hom = (β_ (Yᘁ : C) (Xᘁ : C)).hom :=
    exactPairing_mate_braiding
  have h₃ : @rightAdjointMate C _ _ _ _ p p (t.θ.hom.app X ⊗ₘ t.θ.hom.app Y) =
      t.θ.hom.app (Yᘁ : C) ⊗ₘ t.θ.hom.app (Xᘁ : C) := by
    rw [← (show _ = _ from hX), ← (show _ = _ from hY)]
    exact tensorPairing_rightMate _ _
  rw [t.ribbonObjects_iff_pairing p, t.tensor]
  change @rightAdjointMate C _ _ _ _ p p (((β_ X Y).hom ≫ (β_ Y X).hom) ≫ _) =
    t.θ.hom.app ((Yᘁ : C) ⊗ (Xᘁ : C))
  rw [@comp_rightAdjointMate C _ _ _ _ _ p p p,
    @comp_rightAdjointMate C _ _ _ _ _ p q p, h₁, h₂, h₃, t.tensor]
  simp [doubleBraiding, braiding_naturality]

instance : t.ribbonObjects.IsMonoidal where
  prop_unit := t.ribbonObjects_unit
  prop_tensor _ _ := t.ribbonObjects_tensor

theorem ribbonObjects_rightDual_iff (X : C) : t.ribbonObjects Xᘁ ↔ t.ribbonObjects X := by
  have eq : (t.θ.hom.app X)ᘁᘁ = t.θ.hom.app ((Xᘁ : C)ᘁ : C) := by
    apply (cancel_epi (drinfeldIso X).hom).mp
    exact (drinfeldIso_natural (show X ⟶ X from t.θ.hom.app X)).symm.trans
      (t.natural (drinfeldIso X).hom).symm
  change (t.θ.hom.app (Xᘁ : C))ᘁ = _ ↔ (t.θ.hom.app X)ᘁ = _
  constructor
  · intro h
    apply (rightAdjointMateEquiv (Xᘁ : C) (Xᘁ : C)).injective
    rw [rightAdjointMateEquiv_apply, rightAdjointMateEquiv_apply]
    exact eq.trans h.symm
  · intro h
    exact (congrArg rightAdjointMate h.symm).trans eq

theorem ribbonObjects_dual {X : C} (h : t.ribbonObjects X) :
    t.ribbonObjects (ᘁX) ∧ t.ribbonObjects Xᘁ := by
  refine ⟨(t.ribbonObjects_rightDual_iff _).mp ?_, (t.ribbonObjects_rightDual_iff X).mpr h⟩
  exact t.ribbonObjects.prop_of_iso
    (rightDualIso (inferInstance : ExactPairing (ᘁX : C) X)
      (RightRigidCategory.rightDual (ᘁX : C)).exact) h

end CatLib.BraidingTwist
