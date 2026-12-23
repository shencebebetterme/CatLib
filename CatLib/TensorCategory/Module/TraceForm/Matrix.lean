/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:22:49 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Trace
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import CatLib.TensorCategory.Module.FrobeniusPairing
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The symmetric trace form on internal endomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (p : PivotalStructure C)

/-- Symmetry expressed using the pivot to identify the source with its double dual. -/
def Symmetric {A : C} (f : A ⟶ Aᘁ) : Prop :=
  p.iso.hom.app A ≫ fᘁ = f

theorem Symmetric.pullback {p : PivotalStructure C} {A B : C} {f : B ⟶ Bᘁ}
    (sym : Symmetric p f) (g : A ⟶ B) : Symmetric p (g ≫ f ≫ gᘁ) := by
  have e : g ≫ p.iso.hom.app B = p.iso.hom.app A ≫ (gᘁ)ᘁ := p.iso.hom.naturality g
  unfold Symmetric at *
  rw [comp_rightAdjointMate,comp_rightAdjointMate,Category.assoc,← Category.assoc,
    ← e,Category.assoc,← Category.assoc _ (fᘁ),sym]

variable (X : C)
local notation "D" => (Xᘁ : C)
local notation "E" => ((Xᘁ : C)ᘁ : C)

def pivot : X ⟶ E := p.iso.hom.app X

/-- The trace pairing on X ⊗ X* contracts the middle two legs and
uses the pivot to close the outer two legs. -/
def matrixForm : X ⊗ D ⟶ (X ⊗ D)ᘁ :=
  (p.iso.hom.app X ⊗ₘ 𝟙 D) ≫ (rightDualTensorIso X D).inv

theorem matrix_symmetric : Symmetric p (matrixForm p X) := by
  have cancel : p.iso.hom.app D ≫ (p.iso.hom.app X)ᘁ = 𝟙 D := by
    rw [pivotal_dual_component p (Iso.ext (pivotal_unit_component p)),
      ← comp_rightAdjointMate,p.iso.hom_inv_id_app,rightAdjointMate_id]
    rfl
  apply (cancel_mono (rightDualTensorIso X D).hom).mp
  unfold matrixForm
  rw [p.tensor,comp_rightAdjointMate]
  dsimp only [doubleDualTensor,dualIso,Iso.trans_hom,Iso.symm_hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [rightDualTensor_natural,← Category.assoc ((rightDualTensorIso X D).homᘁ),
    ← comp_rightAdjointMate,Iso.inv_hom_id,rightAdjointMate_id]
  erw [Category.id_comp,
    Iso.inv_hom_id_assoc]
  erw [rightAdjointMate_id,tensorHom_comp_tensorHom,Category.comp_id,cancel]

theorem matrix_eval :
    matrixForm p X ▷ (X ⊗ D) ≫ ε_ (X ⊗ D) ((X ⊗ D)ᘁ) =
      𝟙 ((X ⊗ D) ⊗ X ⊗ D) ⊗≫ X ◁ (ε_ X D ▷ D) ⊗≫ pivot p X ▷ D ≫ ε_ D E := by
  have cap : (rightDualTensorIso X D).inv ▷ (X ⊗ D) ≫ ε_ (X ⊗ D) ((X ⊗ D)ᘁ) =
      ε_ (X ⊗ D) (E ⊗ D) := by
    exact rightDualIso_evaluation (ExactPairing.tensor : ExactPairing (X ⊗ D) (E ⊗ D))
      (RightRigidCategory.rightDual (X ⊗ D)).exact
  rw [matrixForm,comp_whiskerRight,Category.assoc,cap]
  change (pivot p X ⊗ₘ 𝟙 D) ▷ (X ⊗ D) ≫ (𝟙 ((E ⊗ D) ⊗ X ⊗ D) ⊗≫ E ◁ (ε_ X D ▷ D) ⊗≫ ε_ D E) = _
  simp only [tensorHom_def,whiskerLeft_id,Category.comp_id]
  calc
    _ = 𝟙 ((X ⊗ D) ⊗ X ⊗ D) ⊗≫ (pivot p X ▷ ((D ⊗ X) ⊗ D) ≫ E ◁ (ε_ X D ▷ D)) ⊗≫ ε_ D E := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end CatLib.FrobeniusPairing
