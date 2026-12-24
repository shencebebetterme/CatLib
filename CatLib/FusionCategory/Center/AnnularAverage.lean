/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:19:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.CentralAverage
public import CatLib.FusionCategory.Center.AnnularTransfer

/-! # Averaging an arbitrary map between central objects

Pairing with the right dual identifies the action of a loop on an
arbitrary Hom space with the action on functionals. In particular the
Perron-weighted sum intertwines the half-braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

theorem pair_crossing (A B : Center C) (X : C) (f : A.1 ⟶ B.1) :
    let D := (B.1ᘁ : C)
    (((Bᘁ : Center C) ⊗ A).2.β X).hom ≫ X ◁ (D ◁ f ≫ ε_ B.1 D) ≫ (ρ_ X).hom =
      (α_ D A.1 X).hom ≫ D ◁ ((A.2.β X).hom ≫ X ◁ f ≫ (B.2.β X).inv) ≫
        (α_ D B.1 X).inv ≫ ε_ B.1 D ▷ X ≫ (λ_ X).hom := by
  intro D
  let c := dualCrossing (D := D) B.2 X
  change ((α_ D A.1 X).hom ≫ D ◁ (A.2.β X).hom ≫ (α_ D X A.1).inv ≫
    c ▷ A.1 ≫ (α_ X D A.1).hom) ≫ _ = _
  calc
    _ = (α_ D A.1 X).hom ⊗≫ D ◁ (A.2.β X).hom ⊗≫
        (c ▷ A.1 ≫ (X ⊗ D) ◁ f) ⊗≫ X ◁ ε_ B.1 D ⊗≫ (ρ_ X).hom := by monoidal
    _ = (α_ D A.1 X).hom ⊗≫ D ◁ ((A.2.β X).hom ≫ X ◁ f) ⊗≫
        (c ▷ B.1 ≫ (α_ X D B.1).hom ≫ X ◁ ε_ B.1 D ≫ (ρ_ X).hom) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      dsimp only [c]
      rw [dualCrossing_evaluation]
      dsimp only [dualCrossingCap]
      monoidal

theorem pair_close (p : PivotalStructure C) {A B D X : C} (a : A ⊗ X ⟶ B ⊗ X)
    (v : D ⊗ B ⟶ 𝟙_ C) :
    closeStrand (η_ X (Xᘁ)) (pivotalCap p X)
      ((α_ D A X).hom ≫ D ◁ a ≫ (α_ D B X).inv ≫ v ▷ X ≫ (λ_ X).hom) =
      D ◁ pivotalRightClosure p a ≫ v := by
  dsimp only [closeStrand,pivotalRightClosure]
  calc
    _ = 𝟙 (D ⊗ A) ⊗≫ (D ⊗ A) ◁ η_ X (Xᘁ) ⊗≫ D ◁ (a ▷ (Xᘁ : C)) ⊗≫
        (v ▷ (X ⊗ (Xᘁ : C)) ≫ (𝟙_ C) ◁ pivotalCap p X) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem transfer_pair (p : PivotalStructure C) (A B : Center C) (X : C) (f : A.1 ⟶ B.1) :
    transfer p X ((Bᘁ : Center C) ⊗ A) ((B.1ᘁ : C) ◁ f ≫ ε_ B.1 (B.1ᘁ)) =
      (B.1ᘁ : C) ◁ annularTransfer p (B.2.β X).inv A f ≫ ε_ B.1 (B.1ᘁ) := by
  rw [transfer,pair_crossing,pair_close]
  rfl

theorem central_of_pair {A B : Center C} {f : A.1 ⟶ B.1}
    (g : (Bᘁ : Center C) ⊗ A ⟶ 𝟙_ (Center C))
    (h : g.f = (B.1ᘁ : C) ◁ f ≫ ε_ B.1 (B.1ᘁ)) :
    ∃ t : A ⟶ B, t.f = f := by
  let t := (tensorLeftHomEquiv A B (Bᘁ) (𝟙_ (Center C))) g ≫ (ρ_ B).hom
  refine ⟨t, ?_⟩
  simp only [t, tensorLeftHomEquiv,Equiv.coe_fn_mk,Center.comp_f,Center.leftUnitor_inv_f,
    Center.rightUnitor_hom_f,Center.whiskerRight_f,Center.associator_hom_f,Center.whiskerLeft_f]
  change ((λ_ A.1).inv ≫ η_ B.1 (B.1ᘁ) ▷ A.1 ≫ (α_ B.1 (B.1ᘁ : C) A.1).hom ≫
    B.1 ◁ g.f) ≫ (ρ_ B.1).hom = f
  rw [h]
  calc
    _ = 𝟙 A.1 ⊗≫ (η_ B.1 (B.1ᘁ) ▷ A.1 ≫ (B.1 ⊗ (B.1ᘁ : C)) ◁ f) ⊗≫
        B.1 ◁ ε_ B.1 (B.1ᘁ) ⊗≫ 𝟙 _ := by monoidal
    _ = f ⊗≫ (η_ B.1 (B.1ᘁ) ▷ B.1 ⊗≫ B.1 ◁ ε_ B.1 (B.1ᘁ) : (𝟙_ C) ⊗ B.1 ⟶ _) ⊗≫ 𝟙 B.1 := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The group-free analogue of averaging the conjugates of a linear map. -/
def annularAverage (p : PivotalStructure C) (A B : Center C) (f : A.1 ⟶ B.1) : A.1 ⟶ B.1 :=
  ∑ i : SimpleClass C, (fusionFPDim ℂ i.rep : ℂ) • annularTransfer p (B.2.β i.rep).inv A f

/-- The sum is a morphism in the center. -/
theorem annularAverage_central (p : PivotalStructure C)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
    (A B : Center C) (f : A.1 ⟶ B.1) :
    ∃ t : A ⟶ B, t.f = annularAverage p A B f := by
  obtain ⟨g,hg⟩ := functionalAverage_central p hp ((Bᘁ : Center C) ⊗ A)
    ((B.1ᘁ : C) ◁ f ≫ ε_ B.1 (B.1ᘁ))
  apply central_of_pair g
  rw [hg]
  simp only [annularAverage, functionalAverage,transfer_pair,whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul,Preadditive.sum_comp,Linear.smul_comp]

end CatLib.FusionCenter
