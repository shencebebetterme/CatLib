/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:05:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.BraidedInduction

/-! # Braided induction on an arbitrary module category

This version takes values in all module endofunctors and requires no
linearity, abelianness or exactness. The relative center of the action
identifies its values with the two translations of (8.20).
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (C M : Type*) [Category* C] [MonoidalCategory C] [Category* M] [MonoidalLeftAction C M]
local notation "T" => toActionCenter C M
local notation "P" => RelativeCenter.push (curriedActionMop C M)

/-- The tensor functor sending a central object to translation by it. -/
def translationFunctor : Center C ⥤ (ModuleFunctor C M M)ᴹᵒᵖ :=
  P ⋙ (T).asEquivalence.inverse

instance : (translationFunctor C M).Monoidal := by
  letI : (T).asEquivalence.functor.Monoidal := inferInstanceAs (T).Monoidal
  letI := (T).asEquivalence.inverseMonoidal
  unfold translationFunctor
  infer_instance

/-- The relative center construction recovers the explicitly defined module
lineator of central translation on every object. -/
def translationFunctorIso (Z : Center C) :
    (translationFunctor C M).obj Z ≅ mop (centralTranslation Z) :=
  (Functor.FullyFaithful.ofFullyFaithful (T)).preimageIso
    (((T).asEquivalence.counitIso.app ((P).obj Z)) ≪≫
      (DualModuleCategory.translationComparison C M Z).symm)

variable [BraidedCategory C]

/-- The positive and negative functors of §8.7, before imposing any finiteness assumptions. -/
def braidedInduction : C ⥤ (ModuleFunctor C M M)ᴹᵒᵖ :=
  Center.ofBraided C ⋙ translationFunctor C M

def reverseBraidedInduction : Cᴹᵒᵖ ⥤ (ModuleFunctor C M M)ᴹᵒᵖ :=
  unmopFunctor C ⋙ FusionCenter.reverseBraided (A := C) ⋙ translationFunctor C M

instance : (braidedInduction C M).Monoidal := by unfold braidedInduction; infer_instance

instance : (reverseBraidedInduction C M).Monoidal := by unfold reverseBraidedInduction; infer_instance

end CatLib.ModuleFunctor
