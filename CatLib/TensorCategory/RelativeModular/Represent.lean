/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:30:27 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.DualAdjoints

/-! # Representability of invariants after induction -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeModular
open CategoryTheory MonoidalCategory Category TensorFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [RigidCategory C] [RigidCategory D]
  {F : C ⥤ D} [F.Monoidal] {L I : D ⥤ C} (l : L ⊣ F) (a : F ⊣ I)
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {X : D} (e : tensorRight X ⋙ L ≅ I)

def dualUnit (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] :
    (𝟙_ C)ᘁ ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit

/-- A relative modular object represents invariants of the left adjoint. -/
def represent (V : D) : (𝟙_ C ⟶ L.obj V) ≃ (X ⟶ V) :=
  (rightAdjointMateEquiv _ _).trans <|
    ((asIso (flipMap l a V)).symm.homCongr (dualUnit C)).trans <|
      ((further l e).homEquiv _ _).trans <|
        ((Iso.refl _).homCongr (atUnit (F := F) (Xᘁ))).trans
          (rightAdjointMateEquiv X V).symm

theorem represent_mate {V : D} (f : 𝟙_ C ⟶ L.obj V) :
    (represent l a e V f)ᘁ = (further l e).homEquiv _ _
      (flipMap l a V ≫ fᘁ ≫ (dualUnit C).hom) ≫ (atUnit (F := F) (Xᘁ)).hom := by
  rw [← rightAdjointMateEquiv_apply]
  simp only [represent,Equiv.trans_apply,Equiv.apply_symm_apply,Iso.homCongr_apply,
    Iso.refl_inv,Iso.symm_inv,asIso_hom,id_comp,rightAdjointMateEquiv_apply]

theorem represent_natural {U V : D} (f : 𝟙_ C ⟶ L.obj U) (g : U ⟶ V) :
    represent l a e V (f ≫ L.map g) = represent l a e U f ≫ g := by
  apply (rightAdjointMateEquiv X V).injective
  rw [rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply,comp_rightAdjointMate,
    represent_mate,represent_mate,comp_rightAdjointMate,assoc,
    ← flip_natural_assoc,Adjunction.homEquiv_naturality_left,assoc]

/-- The twist by X makes the same invariants corepresented by the unit. -/
def compare (V : D) : (𝟙_ D ⟶ V) ≃ (X ⊗ (ᘁX : D) ⟶ V) :=
  ((εIso F).homCongr (Iso.refl _)).trans <|
    (a.homEquiv _ _).trans <|
      ((Iso.refl _).homCongr (e.app V).symm).trans <|
        (represent l a e (V ⊗ X)).trans (tensorRightHomEquiv X (ᘁX) X V).symm

theorem compare_apply {V : D} (f : 𝟙_ D ⟶ V) :
    tensorRightHomEquiv X (ᘁX) X V (compare l a e V f) =
      represent l a e (V ⊗ X) (a.homEquiv _ _ (η F ≫ f) ≫ e.inv.app V) := by
  simp only [compare,Equiv.trans_apply,Equiv.apply_symm_apply,Iso.homCongr_apply,
    Iso.refl_inv,Iso.refl_hom,id_comp,comp_id,Iso.symm_hom]
  rfl

theorem compare_natural {U V : D} (f : 𝟙_ D ⟶ U) (g : U ⟶ V) :
    compare l a e V (f ≫ g) = compare l a e U f ≫ g := by
  apply (tensorRightHomEquiv X (ᘁX) X V).injective
  rw [compare_apply,tensorRightHomEquiv_naturality,compare_apply,
    ← assoc (η F),Adjunction.homEquiv_naturality_right,assoc,e.inv.naturality]
  change represent l a e _ (_ ≫ _ ≫ L.map (g ▷ X)) = _
  rw [← assoc,represent_natural]

/-- The cancellation at the unit in Proposition 4.7(2) needs only rigidity. -/
def cancel : X ⊗ (ᘁX : D) ≅ 𝟙_ D := by
  let u := compare l a e (𝟙_ D) (𝟙 _)
  have : IsIso u := by
    apply isIso_of_coyoneda_map_bijective
    intro V
    suffices (fun f : 𝟙_ D ⟶ V => u ≫ f) = ⇑(compare l a e V) by
      rw [this]
      exact (compare l a e V).bijective
    funext f
    simpa only [id_comp] using (compare_natural l a e (𝟙 _) f).symm
  exact asIso u

variable {Y : D} (j : tensorLeft Y ⋙ L ≅ I)

/-- The twist by X makes the same invariants corepresented by the unit. -/
def compareLeft (V : D) : (𝟙_ D ⟶ V) ≃ ((Yᘁ : D) ⊗ X ⟶ V) :=
  ((εIso F).homCongr (Iso.refl _)).trans <|
    (a.homEquiv _ _).trans <|
      ((Iso.refl _).homCongr (j.app V).symm).trans <|
        (represent l a e (Y ⊗ V)).trans (tensorLeftHomEquiv X Y (Yᘁ) V).symm

theorem compareLeft_apply {V : D} (f : 𝟙_ D ⟶ V) :
    tensorLeftHomEquiv X Y (Yᘁ) V (compareLeft l a e j V f) =
      represent l a e (Y ⊗ V) (a.homEquiv _ _ (η F ≫ f) ≫ j.inv.app V) := by
  simp only [compareLeft,Equiv.trans_apply,Equiv.apply_symm_apply,Iso.homCongr_apply,
    Iso.refl_inv,Iso.refl_hom,id_comp,comp_id,Iso.symm_hom]
  rfl

theorem compareLeft_natural {U V : D} (f : 𝟙_ D ⟶ U) (g : U ⟶ V) :
    compareLeft l a e j V (f ≫ g) = compareLeft l a e j U f ≫ g := by
  apply (tensorLeftHomEquiv X Y (Yᘁ) V).injective
  rw [compareLeft_apply,tensorLeftHomEquiv_naturality,compareLeft_apply,
    ← assoc (η F),Adjunction.homEquiv_naturality_right,assoc,j.inv.naturality]
  change represent l a e _ (_ ≫ _ ≫ L.map (Y ◁ g)) = _
  rw [← assoc,represent_natural]

/-- The other tensor order supplies a left inverse independently. -/
def cancelLeft : (Yᘁ : D) ⊗ X ≅ 𝟙_ D := by
  let u := compareLeft l a e j (𝟙_ D) (𝟙 _)
  have : IsIso u := by
    apply isIso_of_coyoneda_map_bijective
    intro V
    suffices (fun f : 𝟙_ D ⟶ V => u ≫ f) = ⇑(compareLeft l a e j V) by
      rw [this]
      exact (compareLeft l a e j V).bijective
    funext f
    simpa only [id_comp] using (compareLeft_natural l a e j (𝟙 _) f).symm
  exact asIso u

end CatLib.RelativeModular
