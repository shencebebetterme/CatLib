/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:22:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralTranslationComparison
public import CatLib.CategoryTheory.Monoidal.SumOfUnits

/-! # Reading a central translation at a point of a bimodule -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]

/-- A map at m intertwines the central translation with all returns to m. -/
def CentralReturn (Z : Center C) (m : M) (t : Z.1 ⊙ₗ m ⟶ m) : Prop :=
  ∀ (X : C) (f : X ⊙ₗ m ⟶ m), (centralActionIso Z X m).hom ≫ X ⊴ₗ t ≫ f = Z.1 ⊴ₗ f ≫ t

def SeparatingReturns (Z : Center C) (m : M) : Prop :=
  ∀ (n : M) (f g : n ⟶ Z.1 ⊙ₗ m), (∀ t, CentralReturn Z m t → f ≫ t = g ≫ t) → f = g

namespace CentralTranslationComparison
variable [MonoidalRightAction D M] [b : BimoduleCategory C D M]
    {F : Center C ⥤ Center Dᴹᵒᵖ} [F.Monoidal] (T : CentralTranslationComparison M F)
    (Z : Center C) (m : M)

theorem project (p : (F.obj Z).1.unmop ⟶ 𝟙_ D) :
    CentralReturn Z m ((T.iso Z m).hom ≫ m ⊴ᵣ p ≫ (ρᵣ[D] m).hom) := by
  intro X f
  have nat : μₗ (MonoidalRightAction.actionRight M (F.obj Z).1.unmop) X m ≫ (X ⊙ₗ m) ⊴ᵣ p =
      X ⊴ₗ (m ⊴ᵣ p) ≫ μₗ (MonoidalRightAction.actionRight M (𝟙_ D)) X m := b.naturality p X m
  rw [T.naturality_assoc]
  change _ = (T.iso Z (X ⊙ₗ m)).hom ≫ f ⊵ᵣ (F.obj Z).1.unmop ≫ m ⊴ᵣ p ≫ _
  rw [← MonoidalRightAction.action_exchange_assoc,← MonoidalRightAction.actionUnitIso_hom_naturality,
    T.left,Category.assoc,Category.assoc,← Category.assoc _ ((X ⊙ₗ m) ⊴ᵣ p),nat]
  simp only [Category.assoc,actionHomRight_comp]
  erw [← Category.assoc _ (ρᵣ[D] (X ⊙ₗ m)).hom f,b.unit]

include T in
/-- If the translated central object is a sum of tensor units after
forgetting, projection to each summand gives a separating family. -/
theorem separating [Preadditive D] [HasFiniteBiproducts D] [Preadditive M]
    [HasFiniteBiproducts M] [(MonoidalRightAction.actionLeft D m).Additive]
    (h : IsSumOfTensorUnits (F.obj Z).1.unmop) : SeparatingReturns Z m := by
  obtain ⟨d,⟨e⟩⟩ := h
  intro n f g eq
  let A := MonoidalRightAction.actionLeft D m
  let v := fun _ : Fin d => 𝟙_ D
  apply (cancel_mono ((T.iso Z m).hom ≫ A.map e.hom ≫ (A.mapBiproduct v).hom)).mp
  apply biproduct.hom_ext
  intro i
  have t := eq _ (T.project Z m (e.hom ≫ biproduct.π v i))
  change f ≫ (T.iso Z m).hom ≫ A.map _ ≫ _ = g ≫ (T.iso Z m).hom ≫ A.map _ ≫ _ at t
  rw [A.map_comp] at t
  simp only [Category.assoc,Functor.mapBiproduct_hom]
  erw [biproduct.lift_π]
  apply (cancel_mono (ρᵣ[D] m).hom).mp
  simpa only [Category.assoc] using t

end CentralTranslationComparison
end CatLib
