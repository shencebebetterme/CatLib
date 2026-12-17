/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:51:37 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.BraidedRadford

/-! # EGNO (8.36) with the distinguished object and both Drinfeld maps -/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

private theorem cancelCrossing_braiding {D U V : C} [HasRightDual D] (h : IsTensorInvertible D)
    (s : U ⊗ D ≅ D ⊗ V) (v : U ≅ V) (eq : s.hom = (β_ U D).hom ≫ D ◁ v.hom) :
    (cancelCrossing h s).inv ≫ (cancelCrossing h (β_ U D)).hom = v.inv := by
  have nat : ((Dᘁ : C) ◁ D ◁ v.hom) ≫ (α_ _ _ _).inv ≫ ε_ D (Dᘁ) ▷ V ≫ (λ_ V).hom =
      ((α_ _ _ U).inv ≫ ε_ D (Dᘁ) ▷ U ≫ (λ_ U).hom) ≫ v.hom := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    simp only [Category.assoc]
  apply (cancel_epi (cancelCrossing h s).hom).mp
  rw [Iso.hom_inv_id_assoc]
  dsimp only [cancelCrossing, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, asIso_hom]
  simp only [eq, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% nat, Iso.hom_inv_id, Category.comp_id]

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] [BraidedCategory C] {D : C} (hD : IsDistinguishedObject D)

/-- Theorem 8.10.7, equation (8.36). After applying the braiding and the
evaluation to Radford's explicit conjugation map, one gets the right
dual of the Drinfeld map of L followed by the inverse Drinfeld map of U.
Here L and U are the first and second chosen left duals of X. Their
right duals in this formula are X and L, respectively, so all four
maps have the displayed source and target without strictness. -/
theorem isomorphism_drinfeld (X : C) :
    let L := (ᘁX : C)
    let U := (ᘁL : C)
    let R := (Xᘁ : C)
    let V := (Rᘁ : C)
    (isomorphism k hD).hom.app X ≫ (cancelCrossing (hD.isTensorInvertible k) (β_ U D)).hom =
      (@rightAdjointMate C _ _ L R ⟨X⟩ ⟨V⟩ (drinfeld L X R).hom) ≫ (drinfeld U L X).inv := by
  intro L U R V
  let t := pairing k hD
  let v := drinfeld U L X ≪≫ reverseDrinfeld X R V
  have crossing := t.crossing_drinfeld X L R U V
  rw [drinfeld_reverse_comm] at crossing
  have eq := cancelCrossing_braiding (hD.isTensorInvertible k) (t.component X) v crossing
  exact eq.trans (congrArg (· ≫ (drinfeld U L X).inv) (reverseDrinfeld_inv_eq_mate L X R V))

end CatLib.Radford
