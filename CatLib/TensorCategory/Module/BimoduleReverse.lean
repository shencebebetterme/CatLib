/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:00:27 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.TensorCategory.Module.MiddleAssociator

/-! # Reversing the sides of a bimodule category

For a left `C`, right `D` bimodule, left translation is a module
endofunctor over the reversed tensor category of `D`. Its lineator is
the middle associator. This identifies the left multiplication tensor
functor of ENO, equations (20)–(21), with right translation on the
reversed bimodule, using composition in diagrammatic order.
-/

@[expose] public section

noncomputable section

namespace CatLib.BimoduleCategory
open CategoryTheory Category MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.OplaxLeftLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M]

section
variable [BimoduleCategory C D M]

/-- Left translation is right linear with middle associator as lineator. -/
instance leftTranslation (X : C) : (MonoidalLeftAction.actionLeft M X).RightLinear D :=
  ModuleLineator.ofRightTensorHom _ (middleAssocIso X)
    (middle_naturality_right X) (fun g => middle_naturality_mid X g) (pentagon_right X)

end

attribute [local instance] monoidalOppositeRightAction monoidalOppositeLeftAction

/-- Interchange the two sides, reversing both products. No choice of
duals or finiteness assumption is needed. -/
@[instance_reducible] def reverse (b : BimoduleCategory C D M) :
    BimoduleCategory Dᴹᵒᵖ Cᴹᵒᵖ M where
  translation X := (ModuleFunctor.ofRightLinear D (MonoidalLeftAction.actionLeft M X.unmop)).linear
  naturality {_ _} f Y m := (middle_naturality_left f.unmop m Y.unmop).symm
  tensor Y m X X' := by
    change (middleAssocIso X'.unmop (X.unmop ⊙ₗ m) Y.unmop).hom ≫
        (X'.unmop ⊴ₗ (middleAssocIso X.unmop m Y.unmop).hom) ≫
          (αₗ X'.unmop X.unmop (m ⊙ᵣ Y.unmop)).inv =
      ((αₗ X'.unmop X.unmop m).inv ⊵ᵣ Y.unmop) ≫
        (middleAssocIso (X'.unmop ⊗ X.unmop) m Y.unmop).hom
    apply (cancel_epi ((αₗ X'.unmop X.unmop m).hom ⊵ᵣ Y.unmop)).mp
    rw [MonoidalRightAction.hom_inv_actionHomLeft_assoc,
      ← Category.assoc _ _ (αₗ _ _ _).inv, ← Category.assoc, Iso.comp_inv_eq,
      pentagon_left]
  unit Y m := triangle_left (C := C) m Y.unmop

/-- Left multiplication, as a tensor functor into right module endofunctors. -/
abbrev leftTranslations (b : BimoduleCategory C D M) : Cᴹᵒᵖ ⥤ ModuleFunctor Dᴹᵒᵖ M M :=
  b.reverse.rightTranslations

theorem middleAssocIso_reverse (b : BimoduleCategory C D M) (X : C) (m : M) (Y : D) :
    (letI := b.reverse; middleAssocIso (mop Y) m (mop X)) =
      (middleAssocIso X m Y).symm := by
  apply Iso.ext
  rw [← Iso.inv_eq_inv]
  rfl

end CatLib.BimoduleCategory
