/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:41:48 +08:00
-/
module

public import CatLib.TensorCategory.Center.Adjunction
public import CatLib.FusionCategory.Rigidity.CoefficientEnd

/-! # Evaluating one strand of the central adjoint object -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd.Strands
open CategoryTheory MonoidalCategory Category FusionCenter CentralEnd
open scoped MonoidalCategory CategoryTheory.Prod
set_option maxHeartbeats 700000
attribute [local instance 2000] RightRigidCategory.rightDual
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (P : Presentation C)
set_option quotPrecheck false
local notation "Z" => I.obj (𝟙_ C)
local notation "A" => (I.obj (𝟙_ C)).1
set_option backward.isDefEq.respectTransparency false

/-- The central right adjoint represents endomorphisms of a variable
object, with a left parameter. -/
def families (M : C) : (M ⟶ A) ≃ (tensorLeft M ⟶ 𝟭 C) := by
  let := inductionComparison_isIso P a (𝟙_ C)
  exact ((Iso.homCongr (Iso.refl M) (asIso (inductionComparison P a (𝟙_ C)))).trans
    (P.homEquiv _ _)).trans (Iso.homCongr (Iso.refl _) (MonoidalCategory.rightUnitorNatIso C))

def evaluation (X : C) : A ⊗ X ⟶ X :=
  ((Z).2.β X).hom ≫ X ◁ a.counit.app (𝟙_ C) ≫ (ρ_ X).hom

theorem families_app {M : C} (f : M ⟶ A) (X : C) :
    (families a P M f).app X = f ▷ X ≫ evaluation a X := by
  change 𝟙 _ ≫ (P.homEquiv _ _ (𝟙 _ ≫ f ≫ inductionComparison P a (𝟙_ C))).app X ≫
    (ρ_ X).hom = _
  rw [id_comp,id_comp,P.homEquiv_app,comp_whiskerRight,assoc,assoc]
  unfold inductionComparison
  rw [← assoc _ ((P.ev _).app X),endLift_evaluation,assoc]
  rfl

/-- Move the target parameter across the input using duality. -/
def coefficient (M N : C) : (M ⟶ N ⊗ A) ≃ (tensorLeft M ⟶ tensorLeft N) :=
  (tensorLeftHomEquiv M N (Nᘁ) A).symm.trans <|
    (families a P ((Nᘁ) ⊗ M)).trans <|
      ((DavydovYetter.tensorParameter (𝟭 C) (Nᘁ) M).homCongr (Iso.refl _)).trans
        (((tensorLeftAdjunction N (Nᘁ)).whiskerRight C).homEquiv _ _)

theorem coefficient_app {M N : C} (f : M ⟶ N ⊗ A) (X : C) :
    (coefficient a P M N f).app X =
      f ▷ X ≫ (α_ N A X).hom ≫ N ◁ evaluation a X := by
  simp only [coefficient,Equiv.trans_apply]
  erw [Iso.homCongr_apply,Iso.refl_hom,comp_id]
  erw [DavydovYetter.mate_app,tensorLeftAdjunction,Adjunction.mkOfHomEquiv_homEquiv]
  erw [NatTrans.comp_app,families_app]
  exact DavydovYetter.mate_tensor_eval f (evaluation a X)

/-- Pass the adjoint strand through a prefix before evaluating at the new argument. -/
def slide (N X : C) : (A ⊗ N) ⊗ X ⟶ N ⊗ X :=
  ((Z).2.β N).hom ▷ X ≫ (α_ N A X).hom ≫ N ◁ evaluation a X

omit [RigidCategory C] in
@[reassoc]
theorem slide_natural {N N' : C} (g : N ⟶ N') (X : C) :
    (A ◁ g) ▷ X ≫ slide a N' X = slide a N X ≫ g ▷ X := by
  unfold slide
  rw [← comp_whiskerRight_assoc,(Z).2.naturality,comp_whiskerRight,assoc,
    associator_naturality_left_assoc,← whisker_exchange,assoc,assoc]

def slideEquiv (M N : C) : (M ⟶ A ⊗ N) ≃ (tensorLeft M ⟶ tensorLeft N) :=
  (Iso.homCongr (Iso.refl M) ((Z).2.β N)).trans (coefficient a P M N)

theorem slideEquiv_app {M N : C} (f : M ⟶ A ⊗ N) (X : C) :
    (slideEquiv a P M N f).app X = f ▷ X ≫ slide a N X := by
  simp only [slideEquiv,Equiv.trans_apply,Iso.homCongr_apply,Iso.refl_inv,id_comp,
    coefficient_app,comp_whiskerRight,assoc,slide]

end CatLib.CentralEnd.Strands
