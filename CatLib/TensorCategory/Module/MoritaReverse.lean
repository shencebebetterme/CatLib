/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:14:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualLinear
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor

/-! # Converting the reversed dual comparison (EGNO 7.12.17–18)

The Morita construction (7.36) uses a comparison from `D` to the
reversed dual. Reversing both tensor products gives the comparison
from `Dᴹᵒᵖ` to the dual in Definition 7.12.17.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k]
    {C D M : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Additive] [∀ X : C, (actionLeft M X).Linear k]

/-- Turn a linear tensor equivalence to the reversed dual into a Morita comparison. -/
def ofReverse (t : D ≌ (DualModuleCategory C M k)ᴹᵒᵖ)
    [t.functor.Monoidal] [t.functor.Linear k] :
    MoritaDualEquivalence (C := C) (D := D) k M where
  equiv := (reversedEquivalence t).trans (mopMopEquivalence (DualModuleCategory C M k))
  monoidal := inferInstanceAs ((reversedEquivalence t).functor ⋙
    (mopMopEquivalence (DualModuleCategory C M k)).functor).Monoidal
  linear r f g m := by
    let : t.functor.Additive := Functor.additive_of_preserves_binary_products _
    change (t.functor.map (r • f + g)).unmop.unmop.hom.hom.app m = _
    rw [t.functor.map_add, t.functor.map_smul]
    rfl

end CatLib.MoritaDualEquivalence
