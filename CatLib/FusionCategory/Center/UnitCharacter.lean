/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:20:10 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # The character of a central structure on the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {Z : Center C}

/-- The automorphism obtained by sliding an object past a central lift of
the tensor unit. -/
def unitAction (e : Z.1 ≅ 𝟙_ C) (X : C) : X ≅ X :=
  (λ_ X).symm ≪≫ whiskerRightIso e.symm X ≪≫ Z.2.β X ≪≫ whiskerLeftIso X e ≪≫ ρ_ X

theorem unitAction_hom (e : Z.1 ≅ 𝟙_ C) (X : C) :
    (unitAction e X).hom = (λ_ X).inv ≫ e.inv ▷ X ≫ (Z.2.β X).hom ≫ X ◁ e.hom ≫ (ρ_ X).hom := rfl

/-- Removing the unitors from the transported half-braiding packages
all the unit actions into a single tensor automorphism. -/
def unitAutomorphism (e : Z.1 ≅ 𝟙_ C) : TensorIdentityAut C :=
  TensorIdentityAut.ofUnitHalfBraiding (TensorIdentityAut.transportHalfBraiding Z.2 e)

theorem unitAutomorphism_app (e : Z.1 ≅ 𝟙_ C) (X : C) :
    (unitAutomorphism e).app X = (unitAction e X).hom := by
  change (λ_ X).inv ≫ (e.inv ▷ X ≫ (Z.2.β X).hom ≫ X ◁ e.hom) ≫ (ρ_ X).hom = _
  simp only [unitAction_hom, Category.assoc]

theorem unitAction_naturality (e : Z.1 ≅ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ (unitAction e Y).hom = (unitAction e X).hom ≫ f := by
  rw [← unitAutomorphism_app, ← unitAutomorphism_app, TensorIdentityAut.naturality]

theorem unitAction_tensor (e : Z.1 ≅ 𝟙_ C) (X Y : C) :
    (unitAction e (X ⊗ Y)).hom = (unitAction e X).hom ⊗ₘ (unitAction e Y).hom := by
  simp only [← unitAutomorphism_app, TensorIdentityAut.app_tensor]

/-- Closing the unit action computes the transfer eigenfunctional evaluated
on the chosen generator of its line. -/
theorem unitAction_trace [RigidCategory C] (p : PivotalStructure C) (e : Z.1 ≅ 𝟙_ C) (X : C) :
    e.inv ≫ transfer p X Z e.hom = (leftQuantumTrace ((unitAction e X).hom ≫ p.iso.hom.app X)).asHom := by
  let E := (Xᘁ : C)
  calc
    _ = 𝟙 (𝟙_ C) ⊗≫ (e.inv ▷ (𝟙_ C) ≫ Z.1 ◁ η_ X E) ⊗≫
        ((Z.2.β X).hom ≫ X ◁ e.hom ≫ (ρ_ X).hom) ▷ E ⊗≫ pivotalCap p X := by
      dsimp only [transfer, closeStrand, E]; monoidal
    _ = _ := by
      rw [← whisker_exchange]
      rw [unitAction_hom]
      dsimp only [leftQuantumTrace, End.asHom, pivotalCap, E]
      monoidal

end CatLib.FusionCenter
