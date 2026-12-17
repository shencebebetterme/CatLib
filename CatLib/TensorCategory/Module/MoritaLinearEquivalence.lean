/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:15:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.FusionCategory.MoritaWitness

/-! # Linearity of the equivalence in a Morita witness

The pointwise linearity in EGNO 7.12.17 gives linearity on the actual
endomorphism category. Reversing the tensor order on both sides then
gives the equivalence used in the Morita action of EGNO 7.12.18.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D M : Type*}
  [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  (e : MoritaDualEquivalence (C := C) (D := D) k M)

/-- Place the tensor reversal on the dual category instead of on `D`. -/
def reverseEquivalence : D ≌ (DualModuleCategory C M k)ᴹᵒᵖ :=
  (mopMopEquivalence D).symm.trans (reversedEquivalence e.equiv)

instance reverseEquivalence_monoidal : e.reverseEquivalence.functor.Monoidal :=
  inferInstanceAs ((mopMopEquivalence D).inverse ⋙ (reversedEquivalence e.equiv).functor).Monoidal

variable [∀ X : C, (MonoidalLeftAction.actionLeft M X).Additive]
  [∀ X : C, (MonoidalLeftAction.actionLeft M X).Linear k]

instance reverseEquivalence_additive : e.reverseEquivalence.functor.Additive :=
  inferInstanceAs (mopFunctor D ⋙ e.equiv.functor ⋙ mopFunctor (DualModuleCategory C M k)).Additive

instance reverseEquivalence_linear : e.reverseEquivalence.functor.Linear k where
  map_smul f r := Quiver.Hom.unmop_inj (e.equiv.functor.map_smul r f.mop)

end CatLib.MoritaDualEquivalence
