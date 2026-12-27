/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:26:05 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.DoubleDualEquivalence
public import CatLib.TensorCategory.Distinguished.CrossingInverse
public import CatLib.TensorCategory.Distinguished.UnitSocle

/-! # Radford's fourth-power formula in the unit-cover socle convention

The crossing of the two double duals is evaluated on the double right
dual, so cancellation gives a crossing from the identity to the fourth
dual. The two orientations of conjugation then hold for every exact
pairing of the distinguished object, with the given evaluation as the
contraction in the tensorator. No perfection hypothesis is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {F G H : C ⥤ C} {a : Tensorator F} {b : Tensorator G} {c : Tensorator H} {D : C}

/-- Change the incoming functor by a tensor comparison. -/
def Crossing.changeSource (s : Crossing b c D) (t : TensorComparison a b) :
    Crossing a c D where
  iso X := whiskerRightIso (t.iso.app X) D ≪≫ s.iso X
  natural {X Y} f := by
    change F.map f ▷ D ≫ t.iso.hom.app Y ▷ D ≫ _ = (t.iso.hom.app X ▷ D ≫ _) ≫ _
    rw [← assoc, ← comp_whiskerRight, t.iso.hom.naturality, comp_whiskerRight, assoc, s.natural]
    simp only [assoc]
  tensor X Y := by
    change (a X Y).hom ▷ D ≫ t.iso.hom.app (X ⊗ Y) ▷ D ≫ _ =
      (α_ _ _ _).hom ≫ F.obj X ◁ (t.iso.hom.app Y ▷ D ≫ (s.iso Y).hom) ≫
        (α_ _ _ _).inv ≫ (t.iso.hom.app X ▷ D ≫ (s.iso X).hom) ▷ H.obj Y ≫ _
    rw [← assoc, ← comp_whiskerRight, t.tensor, comp_whiskerRight, assoc, s.tensor]
    simp only [tensorHom_def', comp_whiskerRight, whiskerLeft_comp, assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    monoidal

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {D : C} (hD : IsUnitCoverSocle D)

local notation "r" => rightTensorator C
local notation "l" => leftTensorator C

include k hD in
/-- The crossing can be realized on any left dual of the unit-cover socle. -/
theorem socleCrossing (E : C) [ExactPairing E D] :
    Nonempty (Crossing l r E) := by
  obtain ⟨R, hR⟩ := exists_distinguishedObject k C
  obtain ⟨e⟩ := hD.leftDualIso k hR E
  exact ⟨(twisted k hR).transport e⟩

/-- The fourth right dual at the level of endofunctors. -/
abbrev quadrupleDual (A : Type*) [Category* A] [MonoidalCategory A] [RightRigidCategory A] :=
  doubleDual A ⋙ doubleDual A

theorem quadrupleDual_isEquivalence (A : Type*) [Category* A] [MonoidalCategory A]
    [RigidCategory A] : (quadrupleDual A).IsEquivalence := by
  let : (doubleDual A).IsEquivalence := (doubleDualEquivalence A).isEquivalence_functor
  infer_instance

/-- The fourth power is conjugation by the socle, with its chosen right dual. -/
theorem quadrupleDual_conjugation (E : C) [ExactPairing D E] :
    ∃ i : tensorLeft D ⋙ tensorRight E ≅ quadrupleDual C,
      Nonempty (MonoidalComparison (innerTensor (powerTensor r 0) (hD.isTensorInvertible k) E)
        (composite r r) i) := by
  let hd := hD.isTensorInvertible k
  let := hd.inversePairing E
  obtain ⟨s⟩ := socleCrossing k hD E
  let t := (s.precompose r).changeSource (cancelRightDouble C)
  let : HasRightDual E := @HasRightDual.mk C _ _ E D (hd.inversePairing E)
  let := rightCoherent.monoidal (FusionCenter.doubleDualUnit (C := C))
  refine ⟨t.cancelIso (hd.dual E), ⟨.ofTarget _ (t.cancelIso_tensor (hd.dual E)) ?_ ?_⟩⟩
  · infer_instance
  · intros; rfl

include k hD in
/-- The dual formula, with the socle on the right and any left dual on the left. -/
theorem doubleLeftDual_conjugation (E : C) [ExactPairing E D] :
    ∃ i : doubleLeftDual C ≅ doubleDual C ⋙ tensorLeft E ⋙ tensorRight D,
      ∃ he : IsTensorInvertible E, Nonempty (MonoidalComparison l (innerTensor r he D) i) := by
  obtain ⟨s⟩ := socleCrossing k hD E
  have he : IsTensorInvertible E :=
    (isTensorInvertible_iff_pairing_isIso E D).mpr ((hD.isTensorInvertible k).pairing_isIso_of_second E)
  exact ⟨s.wrap he D, he, ⟨.ofSource _ (s.wrap_tensor he D) (leftMonoidal C)
    (leftMonoidal_μ C)⟩⟩

end CatLib.Radford
