/-
Copyright (c) 2026 shence.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-27 14:23:35 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordConjugation

/-! # Twisted crossings and two-sided duals

For an invertible object the inverses of the two duality maps give an
exact pairing in the other direction. This lets us use an arbitrary
chosen dual and contract conjugates by its specified evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Reverse the two arrows of a perfect pairing of tensor inverses. -/
@[instance_reducible] def IsTensorInvertible.inversePairing {D : C} (hD : IsTensorInvertible D)
    (E : C) [ExactPairing D E] : ExactPairing E D := by
  obtain ⟨_, _⟩ := hD.pairing_isIso E
  refine ⟨inv (ε_ D E), inv (η_ D E), ?_, ?_⟩
  · simpa only [IsIso.inv_comp, inv_whiskerLeft, inv_whiskerRight, IsIso.Iso.inv_hom,
      IsIso.Iso.inv_inv, assoc] using
      IsIso.inv_eq_inv.mpr (ExactPairing.evaluation_coevaluation D E)
  · simpa only [IsIso.inv_comp, inv_whiskerLeft, inv_whiskerRight, IsIso.Iso.inv_hom,
      IsIso.Iso.inv_inv, assoc] using
      IsIso.inv_eq_inv.mpr (ExactPairing.coevaluation_evaluation D E)

namespace Radford

variable {F G : C ⥤ C} {a : Tensorator F} {b : Tensorator G} {D : C}

/-- Conjugation with tensorator contracting the adjacent copies of E and D
by evaluation. The choice of dual need not be the ambient one. -/
def innerTensor (a : Tensorator F) (hD : IsTensorInvertible D) (E : C) [ExactPairing D E] :
    Tensorator (F ⋙ tensorLeft D ⋙ tensorRight E) :=
  letI : HasRightDual E := @HasRightDual.mk C _ _ E D (hD.inversePairing E)
  conjugationTensor a (hD.dual E)

variable (s : Crossing a b D) (hD : IsTensorInvertible D) (E : C) [ExactPairing D E]

/-- Move the crossing object to the left of the outgoing functor, and
its chosen dual to the right. -/
def Crossing.wrap : F ≅ G ⋙ tensorLeft D ⋙ tensorRight E := by
  let := (hD.pairing_isIso E).2
  refine NatIso.ofComponents (fun X =>
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (asIso (η_ D E)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (s.iso X) _) ?_
  intro X Y f
  change F.map f ≫ _ = _ ≫ (D ◁ G.map f) ▷ E
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, s.natural, comp_whiskerRight]

/-- Contract the adjacent E and D by the original evaluation. -/
def contractMiddle (X Y : C) :
    ((D ⊗ X) ⊗ E) ⊗ ((D ⊗ Y) ⊗ E) ≅ (D ⊗ (X ⊗ Y)) ⊗ E :=
  letI : HasRightDual E := @HasRightDual.mk C _ _ E D (hD.inversePairing E)
  (insertMiddle (hD.dual E) X Y).symm

theorem contractMiddle_hom (X Y : C) :
    (contractMiddle hD E X Y).hom =
      ((D ⊗ X) ⊗ E) ◁ (α_ D Y E).hom ≫
      (α_ ((D ⊗ X) ⊗ E) D (Y ⊗ E)).inv ≫
      ((α_ (D ⊗ X) E D).hom ≫ (D ⊗ X) ◁ ε_ D E ≫ (ρ_ (D ⊗ X)).hom) ▷ (Y ⊗ E) ≫
      (α_ (D ⊗ X) Y E).inv ≫ (α_ D X Y).hom ▷ E := by
  let := (hD.pairing_isIso E).1
  let : HasRightDual E := @HasRightDual.mk C _ _ E D (hD.inversePairing E)
  let := ((hD.dual E).pairing_isIso (Eᘁ : C)).2
  have he : inv (η_ E (Eᘁ)) = ε_ D E := IsIso.inv_inv (f := ε_ D E)
  dsimp only [contractMiddle, insertMiddle, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, asIso_inv]
  erw [he]
  simp only [assoc]

/-- The middle contraction cancels the coevaluation in the first wrapped factor. -/
theorem Crossing.wrap_contract (X T : C) :
    (s.wrap hD E).hom.app X ▷ ((D ⊗ T) ⊗ E) ≫ (contractMiddle hD E (G.obj X) T).hom =
      (α_ (F.obj X) (D ⊗ T) E).inv ≫ (α_ (F.obj X) D T).inv ▷ E ≫
      (s.iso X).hom ▷ T ▷ E ≫ (α_ D (G.obj X) T).hom ▷ E := by
  rw [contractMiddle_hom]
  dsimp only [wrap, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, asIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ F.obj X ◁ (η_ D E ▷ D) ▷ (T ⊗ E) ⊗≫
          ((s.iso X).hom ▷ (E ⊗ D) ≫ (D ⊗ G.obj X) ◁ ε_ D E) ▷ (T ⊗ E) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ F.obj X ◁ (η_ D E ▷ D ⊗≫ D ◁ ε_ D E) ▷ (T ⊗ E) ⊗≫
          (s.iso X).hom ▷ (T ⊗ E) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The tensor law when the crossing object is put on the left. -/
theorem Crossing.wrap_tensor (X Y : C) :
    (a X Y).hom ≫ (s.wrap hD E).hom.app (X ⊗ Y) =
      ((s.wrap hD E).hom.app X ⊗ₘ (s.wrap hD E).hom.app Y) ≫
        (innerTensor b hD E X Y).hom := by
  rw [tensorHom_def', assoc]
  change _ = _ ≫ (s.wrap hD E).hom.app X ▷ ((D ⊗ G.obj Y) ⊗ E) ≫
    (contractMiddle hD E (G.obj X) (G.obj Y)).hom ≫ (D ◁ (b X Y).hom) ▷ E
  rw [← assoc ((s.wrap hD E).hom.app X ▷ _), s.wrap_contract]
  dsimp only [wrap, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, asIso_hom]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, s.tensor]
  monoidal

end Radford
end CatLib
