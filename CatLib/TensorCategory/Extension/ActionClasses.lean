/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:11:59 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Lift

/-! # Passing from a braided categorical action to a homomorphism of classes -/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction

open CategoryTheory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (G : Type*) [Group G] (C : Type*) [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [IsBraidedGroupAction G C] [∀ g : G, (act C g).Additive]

/-- Multiplication comparisons make the action on equivalence classes
strictly multiplicative. -/
def braidedClassHom : G →* BraidedAutEquivClass k C :=
  MonoidHom.mk' (fun g => of (braidedEquivalence k C g)) fun g h =>
    of_eq_iff.mpr ⟨(mulIso C g h).symm, inferInstanceAs (mulIso C g h).inv.IsMonoidal⟩

/-- The original action is a coherent lift of that homomorphism. -/
def braidedLift : Lift (braidedClassHom k G C) where
  action := inferInstance
  tensor := inferInstance
  braided := inferInstance
  additive _ := inferInstance
  represents _ := rfl

end CatLib.CategoricalGroupAction
