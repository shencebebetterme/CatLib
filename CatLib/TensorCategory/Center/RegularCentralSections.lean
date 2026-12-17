/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:52:27 +08:00
-/
module

public import CatLib.TensorCategory.Center.RegularCenterAction
public import CatLib.TensorCategory.Center.FactorizationCriterion

/-! # The two central sections in EGNO 8.6.3

With Mathlib's outward half-braidings, the left factor of the enveloping
category gives the negative central embedding and the right factor gives
the positive embedding. Test the crossing on all right translations and
use the equivalence in EGNO 7.13.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.RegularEnvelopingAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
open SandwichLineator FusionCenter
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "W" C => BimoduleFunctor.regularCenter C
section Transport
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem transport_crossing (Z : Center (Center C)) (X : Center C) (m : C) :
    (((mapEquivalence (W C)).obj Z).2.β ((W C).obj X)).hom.unmop.hom.app m ≫
      (μ (W C) X Z.1).unmop.hom.app m =
    (μ (W C) Z.1 X).unmop.hom.app m ≫ m ◁ (Z.2.β X).hom.f := by
  have h := mapEquivalence_crossing (W C) Z X
  have e := congrArg (· ≫ μ (W C) X Z.1) h
  simp only [Category.assoc, δ_μ, Category.comp_id] at e
  exact congrArg (fun f => f.unmop.hom.app m) e

/-- An ordinary crossing acts on regular right translations by the right
lineator of the test translation. -/
theorem transport_positive (Z X : Center C) (m : C) :
    (((mapEquivalence (W C)).obj ((Center.ofBraided (Center C)).obj Z)).2.β
      ((W C).obj X)).hom.unmop.hom.app m = rightMap ((W C).obj X).unmop Z.1 m := by
  have h := transport_crossing ((Center.ofBraided (Center C)).obj Z) X m
  change _ ≫ (μ (W C) X Z).unmop.hom.app m =
    (μ (W C) Z X).unmop.hom.app m ≫ m ◁ (Z.2.β X.1).hom at h
  rw [BimoduleFunctor.regularCenter_tensorator, BimoduleFunctor.regularCenter_tensorator] at h
  rw [regularRight]
  apply (cancel_mono ((α_ m Z.1 X.1).hom ≫ m ◁ (X.2.β Z.1).inv)).mp
  erw [h]
  simp

/-- The reverse crossing moves the translating object back across the test. -/
theorem transport_negative (Z X : Center C) (m : C) :
    (((mapEquivalence (W C)).obj ((reverseBraided (A := Center C)).obj Z)).2.β
      ((W C).obj X)).hom.unmop.hom.app m =
      (α_ m X.1 Z.1).hom ≫ m ◁ (Z.2.β X.1).inv ≫ (α_ m Z.1 X.1).inv := by
  have h := transport_crossing ((reverseBraided (A := Center C)).obj Z) X m
  change _ ≫ (μ (W C) X Z).unmop.hom.app m =
    (μ (W C) Z X).unmop.hom.app m ≫ m ◁ (β_ X Z).inv.f at h
  rw [BimoduleFunctor.regularCenter_tensorator, BimoduleFunctor.regularCenter_tensorator,
    show (β_ X Z).inv.f = (X.2.β Z.1).inv from IsIso.Iso.inv_hom _] at h
  apply (cancel_mono ((α_ m Z.1 X.1).hom ≫ m ◁ (X.2.β Z.1).inv)).mp
  erw [h]
  simp

end Transport

universe u v
variable {k : Type*} [Field k]
    {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {E : Type u} [Category.{v} E] [FiniteMultitensorCategory k E] [MonoidalLeftAction E C]
    (T : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (r : RegularEnvelopingAction T.tensor.obj) [LinearModuleCategory E C k]

local notation "H" => centerTranslation T r
local notation "J" => T.tensor.obj

/-- The action of the left central factor is the negative section. -/
def negativeObjIso (Z : Center C) :
    (H).obj (leftCenter Z) ≅ (mapEquivalence (W C)).obj ((reverseBraided (A := Center C)).obj Z) := by
  refine Center.isoMk ⟨(leftBimoduleIso T r Z).mop.hom, RelativeCenter.comm_of_image (W C)
    (X := (H).obj (leftCenter Z))
    (Y := (mapEquivalence (W C)).obj ((reverseBraided (A := Center C)).obj Z)) _ ?_⟩
  intro X
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  let Y := ((W C).obj X).unmop
  change (((r.iso (lPair Z.1) (m ⊗ X.1)).hom ≫ (ρ_ _).hom ≫ (Z.2.β (m ⊗ X.1)).hom) ≫
    (((mapEquivalence (W C)).obj ((reverseBraided (A := Center C)).obj Z)).2.β
      ((W C).obj X)).hom.unmop.hom.app m) =
    (((H).obj (leftCenter Z)).2.β (mop Y)).hom.unmop.hom.app m ≫
      Y.toFunctor.map ((r.iso (lPair Z.1) m).hom ≫ (ρ_ _).hom ≫ (Z.2.β m).hom)
  rw [transport_negative, ← Category.assoc (r.iso (lPair Z.1) m).hom, Y.toFunctor.map_comp]
  erw [reassoc_of% centerTranslation_left T r Z Y m, regularLeft X Z.1 m]
  simp only [Z.2.monoidal, Category.assoc, Iso.inv_hom_id_assoc]
  simp
  rfl

/-- The action of the right central factor is the positive section. -/
def positiveObjIso (Z : Center C) :
    (H).obj (rightCenter Z) ≅ (mapEquivalence (W C)).obj ((Center.ofBraided (Center C)).obj Z) := by
  refine Center.isoMk ⟨(rightBimoduleIso T r Z).mop.hom, RelativeCenter.comm_of_image (W C)
    (X := (H).obj (rightCenter Z))
    (Y := (mapEquivalence (W C)).obj ((Center.ofBraided (Center C)).obj Z)) _ ?_⟩
  intro X
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext m
  let Y := ((W C).obj X).unmop
  change (((r.iso (rPair Z.1) (Y.toFunctor.obj m)).hom ≫ (λ_ _).hom ▷ Z.1) ≫
    (((mapEquivalence (W C)).obj ((Center.ofBraided (Center C)).obj Z)).2.β
      ((W C).obj X)).hom.unmop.hom.app m) =
    (((H).obj (rightCenter Z)).2.β (mop Y)).hom.unmop.hom.app m ≫
      Y.toFunctor.map ((r.iso (rPair Z.1) m).hom ≫ (λ_ _).hom ▷ Z.1)
  rw [transport_positive, Category.assoc, centerTranslation_right]

/-- Negative comparison, natural in the translating object. -/
def negativeSection :
    Prod.sectL (Center C) (𝟙_ (Center Cᴹᵒᵖ)) ⋙ H ≅
      reverseBraided (A := Center C) ⋙ mapEquivalence (W C) :=
  NatIso.ofComponents (negativeObjIso T r) (by
    intro Z Z' f
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    change (J).map (f.f ×ₘ 𝟙 (mop (𝟙_ C))) ⊵ₗ m ≫ (r.iso (lPair Z'.1) m).hom ≫
      (ρ_ _).hom ≫ (Z'.2.β m).hom =
      ((r.iso (lPair Z.1) m).hom ≫ (ρ_ _).hom ≫ (Z.2.β m).hom) ≫ m ◁ f.f
    erw [r.natural_pair_assoc]
    change (r.iso (lPair Z.1) m).hom ≫ ((f.f ▷ m) ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _
    rw [tensorHom_id, rightUnitor_naturality_assoc, f.comm, Category.assoc, Category.assoc])

/-- Positive comparison, natural in the translating object. -/
def positiveSection :
    CenterOpposite.functor C ⋙ Prod.sectR (𝟙_ (Center C)) (Center Cᴹᵒᵖ) ⋙ H ≅
      Center.ofBraided (Center C) ⋙ mapEquivalence (W C) :=
  NatIso.ofComponents (positiveObjIso T r) (by
    intro Z Z' f
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext m
    change (J).map (𝟙 (𝟙_ C) ×ₘ f.f.mop) ⊵ₗ m ≫ (r.iso (rPair Z'.1) m).hom ≫
      (λ_ _).hom ▷ Z'.1 =
      ((r.iso (rPair Z.1) m).hom ≫ (λ_ _).hom ▷ Z.1) ≫ m ◁ f.f
    erw [r.natural_pair_assoc]
    change (r.iso (rPair Z.1) m).hom ≫ ((𝟙 (𝟙_ C) ▷ m) ⊗ₘ f.f) ≫ _ = _
    rw [id_whiskerRight, id_tensorHom, whisker_exchange, Category.assoc])

end CatLib.InternalHochschild.RegularEnvelopingAction
