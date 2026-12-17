/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:56:23 +08:00
-/
module

public import CatLib.TensorCategory.Center.EndLift
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Tensoring the central induction end

Rigidity lets a tensor factor pass to either side of the representing end.
Both resulting objects represent the same families of natural maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace CatLib.FusionCenter

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The associator interchanges left tensoring with right tensoring. -/
def tensorLeftRightIso (T V : C) : tensorLeft T ⋙ tensorRight V ≅ tensorRight V ⋙ tensorLeft T :=
  NatIso.ofComponents (fun X => α_ T X V) fun f => associator_naturality_middle T f V

end CatLib.FusionCenter

namespace CatLib.CentralEnd
open CatLib.FusionCenter

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (P : Presentation C)

set_option backward.isDefEq.respectTransparency false

/-- Pulling a tensor factor on the left through the universal property of the end. -/
def leftEndEquiv (A T V : C) :
    (A ⟶ T ⊗ P.obj V) ≃ (tensorLeft A ⟶ tensorRight V ⋙ tensorLeft T) :=
  (tensorLeftHomEquiv A T (Tᘁ) _).symm.trans <|
    (P.homEquiv ((Tᘁ) ⊗ A) V).trans <|
      (Iso.homCongr (tensorLeftTensor (Tᘁ) A) (Iso.refl _)).trans <|
        ((tensorLeftAdjunction T (Tᘁ)).whiskerRight C).homEquiv (tensorLeft A) (tensorRight V)

/-- Pulling a tensor factor on the right through the universal property of the end. -/
def rightEndEquiv (A T V : C) :
    (A ⟶ P.obj V ⊗ T) ≃ (tensorLeft A ⟶ tensorRight V ⋙ tensorLeft T) :=
  (tensorRightHomEquiv A (ᘁT) T _).symm.trans <|
    (P.homEquiv (A ⊗ ᘁT) V).trans <|
      (Iso.homCongr (tensorLeftTensor A (ᘁT)) (Iso.refl _)).trans <|
        (((tensorLeftAdjunction (ᘁT) T).whiskerLeft C).homEquiv (tensorLeft A) (tensorRight V)).trans <|
          Iso.homCongr (Iso.refl _) (tensorLeftRightIso T V)

theorem leftEndEquiv_precomp {A B T V : C} (f : A ⟶ B) (g : B ⟶ T ⊗ P.obj V) :
    leftEndEquiv P A T V (f ≫ g) = (curriedTensor C).map f ≫ leftEndEquiv P B T V g := by
  let t := (tensorLeftAdjunction T (Tᘁ)).whiskerRight C
  simp only [leftEndEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    tensorLeftHomEquiv_symm_naturality, homEquiv_precomp]
  refine Eq.trans ?_ (t.homEquiv_naturality_left ((curriedTensor C).map f)
    ((tensorLeftTensor (Tᘁ) B).inv ≫ P.homEquiv _ V ((tensorLeftHomEquiv B T (Tᘁ) _).symm g)))
  apply congrArg ((t.homEquiv _ _) ·)
  ext X
  change (α_ (Tᘁ) A X).inv ≫ ((Tᘁ) ◁ f) ▷ X ≫ _ = (Tᘁ) ◁ (f ▷ X) ≫ (α_ (Tᘁ) B X).inv ≫ _
  rw [associator_inv_naturality_middle_assoc]

theorem rightEndEquiv_precomp {A B T V : C} (f : A ⟶ B) (g : B ⟶ P.obj V ⊗ T) :
    rightEndEquiv P A T V (f ≫ g) = (curriedTensor C).map f ≫ rightEndEquiv P B T V g := by
  let t := (tensorLeftAdjunction (ᘁT) T).whiskerLeft C
  simp only [rightEndEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Iso.refl_inv,
    Category.comp_id, Category.id_comp, tensorRightHomEquiv_symm_naturality, homEquiv_precomp]
  rw [← Category.assoc ((curriedTensor C).map f)]
  apply congrArg (· ≫ (tensorLeftRightIso T V).hom)
  refine Eq.trans ?_ (t.homEquiv_naturality_left ((curriedTensor C).map f)
    ((tensorLeftTensor B (ᘁT)).inv ≫ P.homEquiv _ V ((tensorRightHomEquiv B (ᘁT) T _).symm g)))
  apply congrArg ((t.homEquiv _ _) ·)
  ext X
  change (α_ A (ᘁT) X).inv ≫ (f ▷ (ᘁT)) ▷ X ≫ _ = f ▷ ((ᘁT) ⊗ X) ≫ (α_ B (ᘁT) X).inv ≫ _
  rw [associator_inv_naturality_left_assoc]

/-- Each tensor factor commutes up to isomorphism with the induction end.
Both Hom bijections are natural in the test object, so they determine object isomorphisms. -/
def endCrossingIso (T V : C) : P.obj V ⊗ T ≅ T ⊗ P.obj V := by
  let l (A : C) := leftEndEquiv P A T V
  let r (A : C) := rightEndEquiv P A T V
  let u := (l _).symm (r _ (𝟙 _))
  let v := (r _).symm (l _ (𝟙 _))
  refine ⟨u, v, ?_, ?_⟩
  · apply (r _).injective
    calc
      _ = (curriedTensor C).map u ≫ r _ v := rightEndEquiv_precomp P u v
      _ = (curriedTensor C).map u ≫ l _ (𝟙 _) := by rw [show r _ v = _ from (r _).apply_symm_apply _]
      _ = l _ u := by simpa using (leftEndEquiv_precomp P u (𝟙 _)).symm
      _ = _ := (l _).apply_symm_apply _
  · apply (l _).injective
    calc
      _ = (curriedTensor C).map v ≫ l _ u := leftEndEquiv_precomp P v u
      _ = (curriedTensor C).map v ≫ r _ (𝟙 _) := by rw [show l _ u = _ from (l _).apply_symm_apply _]
      _ = r _ v := by simpa using (rightEndEquiv_precomp P v (𝟙 _)).symm
      _ = _ := (r _).apply_symm_apply _

/-- The crossing corresponds to evaluation of the identity under the two representing
bijections. -/
theorem endCrossingIso_spec (T V : C) :
    leftEndEquiv P _ T V (endCrossingIso P T V).hom = rightEndEquiv P _ T V (𝟙 _) :=
  (leftEndEquiv P _ T V).apply_symm_apply _

end CatLib.CentralEnd
