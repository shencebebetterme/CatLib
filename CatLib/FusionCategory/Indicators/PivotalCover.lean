/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:28:25 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Scaling
public import CatLib.FusionCategory.Indicators.HigherRotationIndicator

/-! # Comparison with pivotal cyclic rotation -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] [RightRigidCategory C] [RightRigidCategory D]

omit [RightRigidCategory C] in
theorem cut_front (T : C) (n : ℕ) :
    (powerCut T 1 n (n+1) rfl).hom = (ρ_ T).hom ▷ tensorPowerObject T n := by
  simp only [powerCut,eqToIso_refl,Iso.trans_refl,tensorPowerConcat,
    Iso.trans_hom,whiskerLeftIso_hom]
  monoidal

omit [RightRigidCategory C] in
theorem cut_back (T : C) (n : ℕ) :
    (powerCut T n 1 (n+1) (by omega)).hom =
      tensorPowerObject T n ◁ (ρ_ T).hom ≫ (append T n).hom := by
  induction n with
  | zero =>
    change (λ_ (T ⊗ 𝟙_ C)).hom ≫ 𝟙 _ = (𝟙_ C) ◁ (ρ_ T).hom ≫ (λ_ T).hom ≫ (ρ_ T).inv
    monoidal
  | succ n ih =>
    have h := powerCut_assoc T 1 n 1 (n+1) (n+1) (n+2) rfl (by omega) (by omega) rfl
    rw [cut_front,cut_front,ih] at h
    apply (cancel_epi (((ρ_ T).hom ▷ tensorPowerObject T n) ▷ tensorPowerObject T 1)).mp
    rw [h]
    simp only [append,tensorPowerObject,Iso.trans_hom,whiskerLeftIso_hom,whiskerLeft_comp,assoc]
    monoidal

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem rotate_pivotal (p : PivotalStructure C) (X Y : C) (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotate k ⟨X,p.iso.app X⟩ Y f = rotateForm p X Y f := by
  obtain ⟨g,rfl⟩ := exists_cup f
  rw [rotate_cup k ⟨X,p.iso.app X⟩,rotateForm_natural_rest]
  have h : rotateForm p X (Xᘁ : C) (η_ X (Xᘁ)) = rotationCup p X := by
    have e := tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft
      (Y := X) (𝟙 (Xᘁ : C))
    rw [whiskerLeft_id,comp_id,comp_id] at e
    change _ ◁ η_ X (Xᘁ) ≫ (α_ _ _ _).inv ≫ ε_ X (Xᘁ) ▷ _ ≫ (λ_ _).hom = _ at e
    unfold rotateForm rotateFormWith
    rw [show rotationCup p X = rotationCup p X ≫ (ρ_ (Xᘁ : C)).inv ▷ X ≫
        (ρ_ (Xᘁ : C)).hom ▷ X by simp [← comp_whiskerRight]]
    conv_rhs => rw [← e]
    monoidal
  rw [h]
  rfl

/-- Equation (5.3) at the level of operators. It implies equality of
traces for every winding. -/
theorem step_pivotal (p : PivotalStructure C) (T : C) (n : ℕ) :
    (step k ⟨T,p.iso.app T⟩ n).toLinearMap = cyclicRotationLinear k p T n := by
  ext f
  change step k ⟨T,p.iso.app T⟩ n f = cyclicRotation p T n f
  rw [step_apply,rotate_pivotal]
  unfold cyclicRotation rotateBlock
  rw [cut_back,← assoc,← rotateForm_natural_first,assoc,← cut_front,
    Iso.inv_hom_id,comp_id]


end CatLib.FusionCenter.PivotalPair
