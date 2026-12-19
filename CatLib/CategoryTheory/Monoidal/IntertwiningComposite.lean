/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:01:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.IntertwiningSquare

/-! # Composition and cancellation of intertwining squares -/

@[expose] public section
noncomputable section
namespace CatLib.FactorTransport
open CategoryTheory MonoidalCategory Category
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y Z T U V W M L N A B D E F H K Q R S : C}
open FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Intertwines
variable {s : A ⊗ X ≅ X ⊗ U} {t : B ⊗ X ≅ X ⊗ V}
    {a : U ⊗ Y ≅ Y ⊗ M} {b : V ⊗ Y ≅ Y ⊗ N}
    {f : A ⟶ B} {g : U ⟶ V} {h : M ⟶ N}

private theorem through_eq (k : Intertwines a b g h) :
    Intertwines (across s a) (across t b) f h ↔ (f ▷ X ≫ t.hom) ▷ Y = (s.hom ≫ X ◁ g) ▷ Y := by
  unfold Intertwines at *
  simp only [across,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    whiskerLeftIso_hom,assoc]
  rw [associator_inv_naturality_left_assoc,← associator_inv_naturality_right,
    ← whiskerLeft_comp_assoc,← k,whiskerLeft_comp,assoc,
    ← associator_naturality_middle_assoc,← comp_whiskerRight_assoc,← comp_whiskerRight_assoc]
  simp only [cancel_epi,cancel_mono]

theorem through_iff [(tensorRight Y).Faithful] (k : Intertwines a b g h) :
    Intertwines (across s a) (across t b) f h ↔ Intertwines s t f g :=
  (through_eq k).trans (tensorRight Y).map_injective.eq_iff

theorem through (l : Intertwines s t f g) (k : Intertwines a b g h) :
    Intertwines (across s a) (across t b) f h :=
  (through_eq k).mpr (congrArg (fun p => p ▷ Y) l)

theorem stack_across (s : A ⊗ X ≅ X ⊗ U) (t : B ⊗ X ≅ X ⊗ V)
    (a : U ⊗ Y ≅ Y ⊗ M) (b : V ⊗ Y ≅ Y ⊗ N) :
    across (stack s t) (stack a b) = stack (across s a) (across t b) := by
  apply Iso.ext
  dsimp only [across,stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,
    whiskerRightIso_hom,Iso.refl_hom]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ t.hom ▷ Y ⊗≫ (s.hom ▷ (V ⊗ Y) ≫ (X ⊗ U) ◁ b.hom)
        ⊗≫ X ◁ a.hom ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Intertwines

def Along (s : A ⊗ X ≅ X ⊗ U) (t : A ⊗ Y ≅ Y ⊗ U) (d : X ≅ Y) : Prop :=
  A ◁ d.hom ≫ t.hom = s.hom ≫ d.hom ▷ U

namespace Along
variable {s : A ⊗ X ≅ X ⊗ U} {s' : A ⊗ Y ≅ Y ⊗ U}
    {t : B ⊗ X ≅ X ⊗ V} {t' : B ⊗ Y ≅ Y ⊗ V} {d : X ≅ Y}

theorem transport (l : Along s s' d) (r : Along t t' d) {f : A ⟶ B} {g : U ⟶ V}
    (h : Intertwines s' t' f g) : Intertwines s t f g := by
  unfold Along at *
  unfold Intertwines at *
  apply (cancel_mono (d.hom ▷ V)).mp
  rw [assoc,← r,← whisker_exchange_assoc,h,← assoc,l,assoc,assoc,whisker_exchange]

theorem tensor (l : Along s s' d) (r : Along t t' d) :
    Along (stack s t) (stack s' t') d := by
  unfold Along at *
  simp only [stack,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,
    whiskerLeftIso_hom,Iso.refl_hom,whiskerLeft_id,comp_id,assoc]
  rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,r,whiskerLeft_comp,assoc,
    associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,l,comp_whiskerRight,
    assoc,associator_naturality_left]

theorem from_factor (s : A ⊗ X ≅ X ⊗ U) (a : U ⊗ Y ≅ Y ⊗ M)
    (v : A ⊗ Z ≅ Z ⊗ M) (d : X ⊗ Y ≅ Z)
    (h : (nest v d).hom = s.hom ▷ Y ≫ (nest (FactorTrees.append d M) a).hom) :
    Along (across s a) v d := by
  apply (cancel_epi (α_ A X Y).hom).mp
  simpa only [nest,FactorTrees.append,across,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom,assoc,Iso.hom_inv_id_assoc] using h

theorem unit {Z T : C} (d : X ⊗ Y ≅ Z ⊗ T) :
    Along (across (Intertwines.unit X) (Intertwines.unit Y))
      (across (Intertwines.unit Z) (Intertwines.unit T)) d := by
  dsimp only [Along,across,Intertwines.unit,FactorTrees.insert,Iso.trans_hom,Iso.symm_hom,
    whiskerLeftIso_hom,whiskerRightIso_hom]
  monoidal

end Along

end CatLib.FactorTransport
