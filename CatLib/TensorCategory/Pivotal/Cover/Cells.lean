/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:20:23 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Cover.Comparison
public import CatLib.TensorCategory.Tannaka.Uniqueness

/-! # Monoidal natural transformations on pivotal covers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [RightRigidCategory C] [RightRigidCategory D] [RightRigidCategory E]
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {F G H : C ⥤ D} [F.Monoidal] [G.Monoidal] [H.Monoidal]
  (a : F ⟶ G) [ha : a.IsMonoidal]

theorem comparison_cell (X : C) :
    (dualComparison F X).inv = a.app (Xᘁ) ≫ (dualComparison G X).inv ≫ (a.app X)ᘁ := by
  have u : a.app (𝟙_ C) ≫ η G = η F := by
    apply (cancel_epi (ε F)).mp
    rw [← assoc,ha.unit,ε_η,ε_η]
  have h : (dualComparison F X).inv ▷ F.obj X ≫ ε_ (F.obj X) ((F.obj X)ᘁ) =
      (a.app (Xᘁ) ≫ (dualComparison G X).inv ≫ (a.app X)ᘁ) ▷ F.obj X ≫
        ε_ (F.obj X) ((F.obj X)ᘁ) := by
    rw [comparison_cap,comp_whiskerRight,comp_whiskerRight,assoc,assoc,
      rightAdjointMate_comp_evaluation,← whisker_exchange_assoc,comparison_cap,
      ← assoc (a.app (Xᘁ) ▷ _),← tensorHom_def,← assoc (a.app _ ⊗ₘ _),← ha.tensor,assoc,← a.naturality_assoc,u]
  apply (cancel_mono (λ_ _).inv).mp
  simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using
    congrArg (tensorRightHomEquiv _ (F.obj X) ((F.obj X)ᘁ) (𝟙_ D)) h

/-- Lemma 3.2. Double-dual comparison is natural in the tensor functor. -/
theorem double_cell (X : C) :
    a.app ((doubleDual C).obj X) ≫ (doubleComparison G X).hom =
      (doubleComparison F X).hom ≫ (doubleDual D).map (a.app X) := by
  let := Tannaka.isIso_of_monoidal a
  have t : (a.app X)ᘁ ≫ (dualComparison F X).hom ≫ a.app (Xᘁ) =
      (dualComparison G X).hom := by
    apply (cancel_epi (dualComparison G X).inv).mp
    apply (cancel_epi (a.app (Xᘁ))).mp
    rw [Iso.inv_hom_id,← assoc (dualComparison G X).inv,← assoc,← assoc,
      ← comparison_cell a,Iso.inv_hom_id,id_comp,comp_id]
  have e := congrArg rightAdjointMate t
  rw [comp_rightAdjointMate,comp_rightAdjointMate] at e
  change a.app ((Xᘁ)ᘁ) ≫ (dualComparison G (Xᘁ : C)).inv ≫ (dualComparison G X).homᘁ =
    ((dualComparison F (Xᘁ : C)).inv ≫ (dualComparison F X).homᘁ) ≫ ((a.app X)ᘁ)ᘁ
  rw [comparison_cell a (Xᘁ : C),← e]
  simp only [assoc]

/-- Lift a 2-cell without changing its components. -/
def cell : map F ⟶ map G where
  app X := ⟨a.app X.obj,by
    change a.app X.obj ≫ G.map X.lift.hom ≫ (doubleComparison G X.obj).hom =
      (F.map X.lift.hom ≫ (doubleComparison F X.obj).hom) ≫ (doubleDual D).map (a.app X.obj)
    rw [← a.naturality_assoc,double_cell,assoc]⟩
  naturality _ _ f := Subtype.ext (a.naturality f.1)

instance cell_monoidal : (cell a).IsMonoidal where
  unit := Subtype.ext ha.unit
  tensor X Y := Subtype.ext (ha.tensor X.obj Y.obj)

theorem cell_id (F : C ⥤ D) [F.Monoidal] : cell (𝟙 F) = 𝟙 (map F) := rfl

theorem cell_comp (b : G ⟶ H) [b.IsMonoidal] : cell (a ≫ b) = cell a ≫ cell b := rfl


theorem comparison_id (X : C) :
    (dualComparison (𝟭 C) X).inv = 𝟙 (Xᘁ : C) := by
  have e := comparison_cap (𝟭 C) X
  change _ ▷ X ≫ ε_ X (Xᘁ) = 𝟙 _ ≫ ε_ X (Xᘁ) ≫ 𝟙 _ at e
  rw [id_comp,comp_id] at e
  apply (cancel_mono (λ_ (Xᘁ : C)).inv).mp
  erw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,e,id_comp]
  simpa using! (tensorRightHomEquiv_whiskerRight_comp_evaluation
    (X := X) (𝟙 (Xᘁ : C)))

theorem double_id (X : C) :
    (doubleComparison (𝟭 C) X).hom = 𝟙 ((doubleDual C).obj X) := by
  have e : (dualComparison (𝟭 C) X).hom = 𝟙 (Xᘁ : C) := by
    apply (cancel_epi (dualComparison (𝟭 C) X).inv).mp
    erw [Iso.inv_hom_id,comp_id,comparison_id]
    rfl
  simp only [doubleComparison,Iso.trans_hom,Iso.symm_hom,dualIso,e,comparison_id]
  erw [rightAdjointMate_id,id_comp]
  rfl

variable (F : C ⥤ D) [F.Monoidal] (K : D ⥤ E) [K.Monoidal]

theorem comparison_comp (X : C) :
    (dualComparison (F ⋙ K) X).inv = K.map (dualComparison F X).inv ≫
      (dualComparison K (F.obj X)).inv := by
  let Y := K.obj (F.obj X)
  have h : (dualComparison (F ⋙ K) X).inv ▷ Y ≫ ε_ Y (Yᘁ) =
      (K.map (dualComparison F X).inv ≫ (dualComparison K (F.obj X)).inv) ▷ Y ≫
        ε_ Y (Yᘁ) := by
    unfold Y
    erw [comparison_cap (F ⋙ K),comp_whiskerRight,assoc (K.map _ ▷ _),comparison_cap,
      μ_natural_left_assoc,← K.map_comp_assoc ((dualComparison F X).inv ▷ _),comparison_cap]
    simp only [CategoryTheory.Functor.comp_map,comp_μ,comp_η,K.map_comp,assoc]
  apply (cancel_mono (λ_ (Yᘁ : E)).inv).mp
  simpa only [tensorRightHomEquiv_whiskerRight_comp_evaluation] using!
    congrArg (tensorRightHomEquiv _ Y (Yᘁ) (𝟙_ E)) h

/-- Lemma 3.1. The comparison is compatible with composition. -/
theorem double_comp (X : C) :
    (doubleComparison (F ⋙ K) X).hom =
      K.map (doubleComparison F X).hom ≫ (doubleComparison K (F.obj X)).hom := by
  have h : (dualComparison (F ⋙ K) X).hom =
      (dualComparison K (F.obj X)).hom ≫ K.map (dualComparison F X).hom := by
    apply (cancel_epi (dualComparison (F ⋙ K) X).inv).mp
    rw [Iso.inv_hom_id,comparison_comp,assoc,Iso.inv_hom_id_assoc,← K.map_comp,
      Iso.inv_hom_id,K.map_id]
    rfl
  simp only [doubleComparison,Iso.trans_hom,Iso.symm_hom,dualIso,h,comparison_comp,
    comp_rightAdjointMate,K.map_comp,assoc,comparison_mate_assoc]

end CatLib.FusionCenter.PivotalPair
