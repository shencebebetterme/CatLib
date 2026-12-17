/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:08:48 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionPairedDimension
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism

/-! # The matrix of the Drinfeld isomorphism on the induced unit

We use the presentation of the induction end with its unit factors removed.
Mating its Drinfeld isomorphism with evaluation expresses every matrix
coefficient as a single component of the universal natural transformation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

section Pairing
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Cut the Drinfeld isomorphism open on an arbitrary input and output.
One may evaluate against any right dual of the output. -/
theorem centerDrinfeld_entry (Z : Center C) {U V T : C} (q : ExactPairing V T)
    (i : U ⟶ Z.1) (p : Z.1 ⟶ V) :
    let e := rightDualIso (X := V) HasRightDual.exact q
    (i ≫ centerDrinfeld Z ≫ (doubleDual C).map p ≫ e.invᘁ) ▷ T ≫ ε_ T (Tᘁ) =
      i ▷ T ≫ (Z.2.β T).hom ≫ T ◁ p ≫ q.evaluation' := by
  intro e
  have cap : e.inv ▷ V ≫ ε_ V (Vᘁ) = q.evaluation' := by
    have hv := rightDualIso_evaluation (X := V) HasRightDual.exact q
    change e.hom ▷ V ≫ q.evaluation' = ε_ V (Vᘁ) at hv
    rw [← hv, ← Category.assoc, ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight, Category.id_comp]
  change (i ≫ centerDrinfeld Z ≫ (pᘁ)ᘁ ≫ e.invᘁ) ▷ T ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc ((pᘁ)ᘁ) e.inv, rightAdjointMate_comp_evaluation (pᘁ),
    ← whisker_exchange_assoc (centerDrinfeld Z) e.inv, ← whisker_exchange_assoc (centerDrinfeld Z) (pᘁ),
    centerDrinfeld_evaluation, Z.2.naturality_assoc, Z.2.naturality_assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, cap]

/-- The product exact pairing on the conjugate object A ⊗ A*. -/
@[instance_reducible] def conjugatePairing (A : C) : ExactPairing (A ⊗ (Aᘁ : C)) (((Aᘁ : C)ᘁ : C) ⊗ (Aᘁ : C)) :=
  @ExactPairing.tensor _ _ _ A (Aᘁ : C) (Aᘁ : C) ((Aᘁ : C)ᘁ : C) inferInstance inferInstance

/-- The evaluation on a conjugate factor reduces to the single test object A**. -/
theorem conjugateProjection_evaluation {U : C} (A : C) (F : tensorLeft U ⟶ tensorRight (𝟙_ C)) :
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let T := D ⊗ B
    let a := (α_ U T A).hom ≫ F.app (T ⊗ A) ≫ (α_ T A (𝟙_ C)).hom
    tensorRightHomEquiv (U ⊗ T) A B (T ⊗ (A ⊗ (𝟙_ C))) a ≫
      (α_ T (A ⊗ (𝟙_ C)) B).hom ≫ T ◁ ((ρ_ A).hom ▷ B) ≫ (conjugatePairing A).evaluation' =
      (α_ U D B).inv ≫ (F.app D ≫ (ρ_ D).hom) ▷ B ≫ ε_ B D := by
  intro B D T a
  let val (S : C) : U ⊗ S ⟶ S ⊗ (𝟙_ C) := F.app S
  let c : T ⊗ A ⟶ D := (α_ D B A).hom ≫ D ◁ ε_ A B ≫ (ρ_ D).hom
  have hn : val (T ⊗ A) ≫ c ▷ (𝟙_ C) = U ◁ c ≫ val D := (F.naturality c).symm
  have cap : (conjugatePairing A).evaluation' = 𝟙 (T ⊗ (A ⊗ B)) ⊗≫ D ◁ (ε_ A B ▷ B) ⊗≫ ε_ B D := rfl
  rw [cap]
  calc
    _ = 𝟙 (U ⊗ T) ⊗≫ (U ⊗ T) ◁ η_ A B ⊗≫ (val (T ⊗ A) ≫ c ▷ (𝟙_ C)) ▷ B ⊗≫ (ρ_ D).hom ▷ B ⊗≫ ε_ B D := by
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk, a, c, T, D, B, val]
      monoidal
    _ = 𝟙 (U ⊗ T) ⊗≫ (U ⊗ D) ◁ ((B ◁ η_ A B) ⊗≫ (ε_ A B ▷ B)) ⊗≫
        (val D ≫ (ρ_ D).hom) ▷ B ⊗≫ ε_ B D := by
      rw [hn]
      dsimp only [c, T, val]
      monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; dsimp only [val]; monoidal

/-- The tensor of the bidual comparison and the inverse mate has the same
open contraction as the divided simple diagonal. -/
theorem conjugateLift_evaluation {A : C} (s : A ≅ ((Aᘁ : C)ᘁ : C)) :
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let T := D ⊗ B
    let U := A ⊗ B
    let v := (s.hom ⊗ₘ s.invᘁ) ≫ (doubleDualTensor A B).hom
    (v ≫ (rightDualTensorIso A B).invᘁ) ▷ T ≫ ε_ T (Tᘁ) =
      (α_ U D B).inv ≫ (U ◁ s.inv ≫ (α_ A B A).hom ≫ A ◁ ε_ A B ≫ (ρ_ A).hom ≫ s.hom) ▷ B ≫ ε_ B D := by
  intro B D T U v
  let e := rightDualTensorIso A B
  let q : ExactPairing T (D ⊗ (Dᘁ : C)) :=
    @ExactPairing.tensor _ _ _ D B (Dᘁ : C) D inferInstance inferInstance
  let t := rightDualTensorIso D B
  have invs : e.homᘁ ≫ e.invᘁ = 𝟙 _ := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  have ev : t.inv ▷ T ≫ ε_ T (Tᘁ) = q.evaluation' := by
    have h := rightDualIso_evaluation (X := T) HasRightDual.exact q
    change t.hom ▷ T ≫ q.evaluation' = ε_ T (Tᘁ) at h
    rw [← h, ← Category.assoc, ← comp_whiskerRight, t.inv_hom_id, id_whiskerRight, Category.id_comp]
  change (((s.hom ⊗ₘ s.invᘁ) ≫ t.inv ≫ e.homᘁ) ≫ e.invᘁ) ▷ T ≫ _ = _
  rw [Category.assoc, Category.assoc, invs, Category.comp_id, comp_whiskerRight, Category.assoc, ev]
  change _ ▷ T ≫ (𝟙 ((D ⊗ (Dᘁ : C)) ⊗ T) ⊗≫ D ◁ (ε_ D (Dᘁ) ▷ B) ⊗≫ ε_ B D) = _
  calc
    _ = 𝟙 (U ⊗ T) ⊗≫ (A ◁ (s.invᘁ ▷ D)) ▷ B ⊗≫
        (s.hom ▷ ((Dᘁ : C) ⊗ D) ≫ D ◁ ε_ D (Dᘁ)) ▷ B ⊗≫ ε_ B D := by
      rw [tensorHom_def']
      dsimp only [T, U, B, D]
      monoidal
    _ = 𝟙 (U ⊗ T) ⊗≫ (A ◁ (s.invᘁ ▷ D ≫ ε_ D (Dᘁ))) ▷ B ⊗≫ s.hom ▷ B ⊗≫ ε_ B D := by
      rw [← whisker_exchange]
      dsimp only [T, U, B, D]
      monoidal
    _ = _ := by
      rw [rightAdjointMate_comp_evaluation]
      dsimp only [T, U]
      monoidal

/-- Evaluate two morphisms to a double dual against an isomorphic right dual. -/
theorem bidual_hom_ext {U V T : C} (e : (Vᘁ : C) ≅ T) (a b : U ⟶ (doubleDual C).obj V)
    (h : (a ≫ e.invᘁ) ▷ T ≫ ε_ T (Tᘁ) = (b ≫ e.invᘁ) ▷ T ≫ ε_ T (Tᘁ)) : a = b := by
  apply (cancel_mono (dualIso e).inv).1
  apply (cancel_mono (λ_ _).inv).1
  exact (tensorRightHomEquiv_whiskerRight_comp_evaluation _).symm.trans <|
    (congrArg (tensorRightHomEquiv _ T (Tᘁ) _) h).trans (tensorRightHomEquiv_whiskerRight_comp_evaluation _)

end Pairing
end CatLib.FusionCenter
