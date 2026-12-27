/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:05:49 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralMarking

/-! # Lifting a central marking

The tensor equation implies the unit equation by cancellation of a single
marked unit. Thus a central marking gives a braided functor to the center
with exactly its specified underlying maps and tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsCentralMarking
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {B H : Type*} [Category* B] [Category* H] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalCategory H] {J : B ⥤ H} [J.Monoidal] {b : ∀ T, HalfBraiding (J.obj T)}
    (h : IsCentralMarking J b)

/-- Centrality can be checked after tensoring with a cancellable object. -/
theorem central_of_whiskerRight {X Y Z : Center H} [(tensorRight Z.1).Faithful]
    (f : X.1 ⟶ Y.1) (g : X ⊗ Z ⟶ Y ⊗ Z) (e : g.f = f ▷ Z.1) (m : H) :
    f ▷ m ≫ (Y.2.β m).hom = (X.2.β m).hom ≫ m ◁ f := by
  have q : g.f ▷ m ≫ (crossProduct (Y.2.β m) (Z.2.β m)).hom =
      (crossProduct (X.2.β m) (Z.2.β m)).hom ≫ m ◁ g.f := g.comm m
  rw [e] at q
  simp only [crossProduct,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    whiskerLeftIso_hom,Category.assoc] at q
  rw [associator_naturality_left_assoc,← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,← associator_naturality_middle,
    ← comp_whiskerRight_assoc,← comp_whiskerRight_assoc] at q
  simp only [cancel_epi,cancel_mono] at q
  exact (tensorRight Z.1).map_injective q

/-- Lift the given arrows using naturality in the marking. -/
def centerLift : B ⥤ Center H where
  obj X := ⟨J.obj X,b X⟩
  map f := ⟨J.map f,h.natural f⟩
  map_id _ := Center.ext _ _ (J.map_id _)
  map_comp f g := Center.ext _ _ (J.map_comp f g)

def tensorator (X Y : B) :
    h.centerLift.obj X ⊗ h.centerLift.obj Y ≅ h.centerLift.obj (X ⊗ Y) :=
  Center.isoMk ⟨μ J X Y,h.tensor X Y⟩

def unitor : 𝟙_ (Center H) ≅ h.centerLift.obj (𝟙_ B) := by
  let I := 𝟙_ B
  let Q := h.centerLift.obj I
  let g := λ_ Q ≪≫ h.centerLift.mapIso (λ_ I).symm ≪≫ (h.tensorator I I).symm
  let : (tensorRight Q.1).Faithful := Functor.Faithful.of_iso
    ((rightUnitorNatIso H).symm ≪≫ (tensoringRight H).mapIso (εIso J))
  refine Center.isoMk ⟨ε J,central_of_whiskerRight _ g.hom ?_⟩
  apply (cancel_mono (μ J I I)).mp
  apply (cancel_mono (J.map (λ_ I).hom)).mp
  rw [Category.assoc,Category.assoc]
  erw [← left_unitality J I]
  have u : g.hom ≫ (h.tensorator I I).hom ≫ h.centerLift.map (λ_ I).hom = (λ_ Q).hom := by
    simp [g]
    exact Category.comp_id _
  exact congrArg Center.Hom.f u

instance : h.centerLift.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := h.unitor
  μIso := h.tensorator
  μIso_hom_natural_left := fun f Y => Center.ext _ _ (μ_natural_left J f Y)
  μIso_hom_natural_right := fun X f => Center.ext _ _ (μ_natural_right J X f)
  associativity := fun X Y Z => Center.ext _ _ (associativity J X Y Z)
  left_unitality := fun X => Center.ext _ _ (left_unitality J X)
  right_unitality := fun X => Center.ext _ _ (right_unitality J X) }

instance : h.centerLift.Braided where
  braided X Y := Center.ext _ _ (h.braided X Y)

end CatLib.IsCentralMarking
