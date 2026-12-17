/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:13:07 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MultiplicationFunctor
public import CatLib.TwoCategory.Modules.Relative.FreeDetection

/-! # The tensor embedding into loops at the free bimodule

Work directly with the two commuting outer actions. The left translations
by objects of the reversed first factor compose in the order of C. A
bimodule transformation between them is determined at the tensor unit
because the images of the two right actions generate the Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite DeligneTensorProduct
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u

variable (k : Type u) [Field k] [IsAlgClosed k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]
local notation "E" => FusionProduct k Cᴹᵒᵖ C
local notation "U" => free k C
local notation "L" => freeLeftFactor k C
local notation "R" => freeRightFactor k C

section
local instance : (L).Additive := inferInstanceAs (leftFactor k Cᴹᵒᵖ C).Additive
local instance : (R).Additive := inferInstanceAs (rightFactor k Cᴹᵒᵖ C).Additive
local instance : (L).Linear k := inferInstanceAs ((leftFactor k Cᴹᵒᵖ C).Linear k)
local instance : (R).Linear k := inferInstanceAs ((rightFactor k Cᴹᵒᵖ C).Linear k)

/-- Left tensoring by arbitrary objects of the Deligne product. -/
def freeEnd : (E)ᴹᵒᵖ ⥤ EndMonoidal (U) := multiplicationFunctor k (freeTranslations k C)

instance : (freeEnd k C).Monoidal :=
  inferInstanceAs (multiplicationFunctor k (freeTranslations k C)).Monoidal

instance : (freeEnd k C).Additive :=
  inferInstanceAs (multiplicationFunctor k (freeTranslations k C)).Additive

instance : (freeEnd k C).Linear k :=
  inferInstanceAs ((multiplicationFunctor k (freeTranslations k C)).Linear k)
end

local notation "J" => freeEnd k C

/-- The two bimodule equivariance squares determine the transformation at every object. -/
theorem freeEnd_components {X Y : (E)ᴹᵒᵖ} (a : (J).obj X ⟶ (J).obj Y) :
    ∃! f : X.unmop ⟶ Y.unmop, ∀ m : E, a.hom.hom.app m = f ▷ m :=
  existsUnique_tensorLeft_of_factors k Cᴹᵒᵖ C (X := X.unmop) (Y := Y.unmop) a.hom.hom
    (fun m x => a.hom.left x.unmop m) (fun m y => a.hom.right (mop y) m)

/-- All left translations form a full tensor subcategory of endomorphisms. -/
def freeEndFullyFaithful : (J).FullyFaithful where
  preimage a := (freeEnd_components k C a).exists.choose.mop
  map_preimage a := hom_ext (NatTrans.ext (funext fun m =>
    ((freeEnd_components k C a).exists.choose_spec m).symm))
  preimage_map f := Quiver.Hom.unmop_inj
    ((freeEnd_components k C ((J).map f)).unique
      (freeEnd_components k C ((J).map f)).exists.choose_spec (fun _ => rfl))

/-- The embedding of C, now in the bicategory carrying the relative tensor. -/
def freeAction : C ⥤ EndMonoidal (U) :=
  (mopMopEquivalence C).inverse ⋙ reversedFunctor (leftFactor k Cᴹᵒᵖ C) ⋙ (J)

instance : (freeAction k C).Monoidal := by unfold freeAction; infer_instance

local notation "A" => mopFunctor C ⋙ leftFactor k Cᴹᵒᵖ C ⋙ mopFunctor (E) ⋙ (J)

instance : (freeAction k C).Additive := inferInstanceAs (A).Additive
instance : (freeAction k C).Linear k := inferInstanceAs ((A).Linear k)

theorem freeAction_obj (X : C) (m : E) :
    ((freeAction k C).obj X).obj.toFunctor.obj m = (leftFactor k Cᴹᵒᵖ C).obj (mop X) ⊗ m :=
  rfl

/-- The first factor of the free bimodule embeds fully faithfully into its loops. -/
def freeActionFullyFaithful : (freeAction k C).FullyFaithful :=
  (mopEquiv C).fullyFaithfulFunctor.comp ((leftFullyFaithful k Cᴹᵒᵖ C).comp
    ((mopEquiv (E)).fullyFaithfulFunctor.comp (freeEndFullyFaithful k C)))

end CatLib.FiniteSemisimpleBimoduleCategory
