/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:17:23 +08:00
-/
module

public import CatLib.TensorCategory.Center.SectionTransport
public import CatLib.TensorCategory.Module.InternalHomDuality

/-! # Evaluating central morphisms with a module coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : C}
    {M : Type*} [Category* M] [MonoidalLeftAction C M] {m n p : M}

variable {X Y T : C}

/-- Evaluate the final tensor factor against a module morphism. -/
def evaluate (f : X ⟶ Y ⊗ A) (a : A ⊙ₗ m ⟶ n) : X ⊙ₗ m ⟶ Y ⊙ₗ n :=
  f ⊵ₗ m ≫ (αₗ Y A m).hom ≫ Y ⊴ₗ a

theorem evaluate_coeff (f : X ⟶ Y ⊗ A) (g : A ⟶ B) (a : B ⊙ₗ m ⟶ n) :
    evaluate (f ≫ Y ◁ g) a = evaluate f (g ⊵ₗ m ≫ a) := by
  simp [evaluate,whiskerLeft_actionHomLeft]

theorem evaluate_plain (f : X ⟶ Y) (a : m ⟶ n) :
    evaluate (f ≫ (ρ_ Y).inv ≫ Y ◁ 𝟙 (𝟙_ C)) ((λₗ[C] m).hom ≫ a) =
    f ⊵ₗ m ≫ Y ⊴ₗ a := by
  simp [evaluate]
  rw [← rightUnitor_actionHom_assoc,← comp_actionHomLeft_assoc (ρ_ Y).inv,Iso.inv_hom_id,id_actionHomLeft,Category.id_comp]

theorem evaluate_comp (f : X ⟶ Y ⊗ A) (g : Y ⟶ T ⊗ B) (a : A ⊙ₗ m ⟶ n)
    (b : B ⊙ₗ n ⟶ p) :
    evaluate (f ≫ g ▷ A ≫ (α_ T B A).hom ≫ T ◁ 𝟙 (B ⊗ A))
      ((αₗ B A m).hom ≫ B ⊴ₗ a ≫ b) =
    evaluate f a ≫ evaluate g b := by
  simp [evaluate,whiskerRight_actionHomLeft,actionAssociator_hom,action_exchange_assoc,
    -actionHomLeft_action]

theorem evaluate_left (T : C) (f : X ⟶ Y ⊗ A) (a : A ⊙ₗ m ⟶ n) :
    evaluate (T ◁ f ≫ (α_ T Y A).inv) a =
      (αₗ T X m).hom ≫ T ⊴ₗ evaluate f a ≫ (αₗ T Y n).inv := by
  simp [evaluate,whiskerLeft_actionHomLeft,actionIso_inv,-inv_actionHomLeft,actionAssociator_hom,-actionHomLeft_action]

theorem evaluate_post (f : X ⟶ Y ⊗ A) (a : A ⊙ₗ m ⟶ n) (g : Y ⟶ T) :
    evaluate (f ≫ g ▷ A) a = evaluate f a ≫ g ⊵ₗ n := by
  simp [evaluate,whiskerRight_actionHomLeft,action_exchange,-actionHomLeft_action]

theorem evaluate_pre (f : X ⟶ Y) (g : Y ⟶ T ⊗ A) (a : A ⊙ₗ m ⟶ n) :
    evaluate (f ≫ g) a = f ⊵ₗ m ≫ evaluate g a := by
  simp [evaluate]

theorem evaluate_hom [RigidCategory C] (h : ModuleInternalHom C m n A) (f : X ⟶ Y ⊗ A) :
    evaluate f h.eval = (h.actTarget Y (Yᘁ)).homEquiv f := by
  rw [(h.actTarget Y (Yᘁ)).homEquiv_eq]
  change _ = f ⊵ₗ m ≫ (h.actTarget Y (Yᘁ)).eval
  rw [h.actTarget_eval]
  rfl
end CatLib.SectionTransport
