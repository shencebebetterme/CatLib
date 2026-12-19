/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:36:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor

/-! # Naturality squares for crossings past generators -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeHalfBraiding Category
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y Z A B : C}
set_option backward.isDefEq.respectTransparency false

/-- The naturality square in the test object for a proposed half-braiding. -/
def CrossingSquare (s : X ⊗ Y ≅ Y ⊗ X) (t : X ⊗ Z ≅ Z ⊗ X) (f : Y ⟶ Z) : Prop :=
  X ◁ f ≫ t.hom = s.hom ≫ f ▷ X

namespace CrossingSquare

variable {s : X ⊗ Y ≅ Y ⊗ X} {t : X ⊗ Z ≅ Z ⊗ X}

theorem refl (s : X ⊗ Y ≅ Y ⊗ X) : CrossingSquare s s (𝟙 Y) := by simp [CrossingSquare]

theorem comp {u : X ⊗ A ≅ A ⊗ X} {f : Y ⟶ Z} {g : Z ⟶ A}
    (a : CrossingSquare s t f) (b : CrossingSquare t u g) : CrossingSquare s u (f ≫ g) := by
  unfold CrossingSquare at *
  rw [whiskerLeft_comp,assoc,b,← assoc,a,assoc,comp_whiskerRight]

theorem symm {e : Y ≅ Z} (a : CrossingSquare s t e.hom) : CrossingSquare t s e.inv := by
  unfold CrossingSquare at *
  apply (cancel_epi (X ◁ e.hom)).mp
  rw [← assoc,← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,id_comp,← assoc,a,
    assoc,← comp_whiskerRight,Iso.hom_inv_id,id_whiskerRight,comp_id]

theorem tensor {f : Y ⟶ Z} {u : X ⊗ A ≅ A ⊗ X} {v : X ⊗ B ≅ B ⊗ X} {g : A ⟶ B}
    (a : CrossingSquare s t f) (b : CrossingSquare u v g) :
    CrossingSquare (crossTests s u) (crossTests t v) (f ⊗ₘ g) := by
  unfold CrossingSquare at *
  simp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,assoc]
  rw [MonoidalCategory.tensorHom_def,whiskerLeft_comp,assoc,associator_inv_naturality_right_assoc,
    whisker_exchange_assoc,associator_naturality_right_assoc,← whiskerLeft_comp_assoc,b,
    whiskerLeft_comp,assoc,associator_inv_naturality_middle,
    associator_inv_naturality_middle_assoc,← comp_whiskerRight_assoc,a,comp_whiskerRight,assoc,
    associator_naturality_left_assoc,← whisker_exchange_assoc,associator_inv_naturality_left_assoc,
    comp_whiskerRight]

theorem associator (s : X ⊗ Y ≅ Y ⊗ X) (t : X ⊗ Z ≅ Z ⊗ X) (u : X ⊗ A ≅ A ⊗ X) :
    CrossingSquare (crossTests (crossTests s t) u) (crossTests s (crossTests t u))
      (α_ Y Z A).hom := by
  unfold CrossingSquare
  dsimp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  monoidal

theorem left_unit (s : X ⊗ Y ≅ Y ⊗ X) :
    CrossingSquare (crossTests (ρ_ X ≪≫ (λ_ X).symm) s) s (λ_ Y).hom := by
  unfold CrossingSquare
  dsimp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  monoidal

def transport (s : X ⊗ Y ≅ Y ⊗ X) (e : Y ≅ Z) : X ⊗ Z ≅ Z ⊗ X :=
  whiskerLeftIso X e.symm ≪≫ s ≪≫ whiskerRightIso e X

theorem transport_hom (s : X ⊗ Y ≅ Y ⊗ X) (e : Y ≅ Z) :
    CrossingSquare s (transport s e) e.hom := by
  change X ◁ e.hom ≫ X ◁ e.inv ≫ s.hom ≫ e.hom ▷ X = _
  rw [← whiskerLeft_comp_assoc,Iso.hom_inv_id,whiskerLeft_id,id_comp]

theorem unique {u : X ⊗ Z ≅ Z ⊗ X} {e : Y ≅ Z}
    (a : CrossingSquare s t e.hom) (b : CrossingSquare s u e.hom) : t = u :=
  Iso.ext ((cancel_epi (X ◁ e.hom)).mp (Eq.trans a (Eq.symm b)))

theorem crossTests_injective (v : X ⊗ Z ≅ Z ⊗ X) [(tensorRight Z).Faithful] :
    Function.Injective (fun s : X ⊗ Y ≅ Y ⊗ X => crossTests s v) := by
  intro s t e
  have h := congrArg Iso.hom e
  simp only [crossTests,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
    cancel_epi,cancel_mono] at h
  exact Iso.ext ((tensorRight Z).map_injective h)


variable {U V L M : C}

/-- The coordinate map from a pair of factors to the product of two pairs. -/
def pairMap (A : C) (f : B ⊗ L ≅ L ⊗ B) (g : U ⊗ V ≅ L ⊗ M) :
    ((A ⊗ B) ⊗ U) ⊗ V ≅ (A ⊗ L) ⊗ B ⊗ M :=
  α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ g) ≪≫ (α_ _ _ _).symm ≪≫
    ((α_ _ _ _ ≪≫ (Iso.refl _ ⊗ᵢ f) ≪≫ (α_ _ _ _).symm) ⊗ᵢ Iso.refl _) ≪≫ α_ _ _ _

theorem pairMap_hom (a : X ⊗ A ≅ A ⊗ X)
    {b : X ⊗ B ≅ B ⊗ X} {l : X ⊗ L ≅ L ⊗ X} {m : X ⊗ M ≅ M ⊗ X}
    {u : X ⊗ U ≅ U ⊗ X} {v : X ⊗ V ≅ V ⊗ X}
    {f : B ⊗ L ≅ L ⊗ B} {g : U ⊗ V ≅ L ⊗ M}
    (hf : CrossingSquare (crossTests b l) (crossTests l b) f.hom)
    (hg : CrossingSquare (crossTests u v) (crossTests l m) g.hom) :
    CrossingSquare (crossTests (crossTests (crossTests a b) u) v)
      (crossTests (crossTests a l) (crossTests b m)) (pairMap A f g).hom :=
  (associator _ _ _).comp (((refl _).tensor hg).comp ((associator _ _ _).symm.comp
    ((((associator _ _ _).comp (((refl _).tensor hf).comp (associator _ _ _).symm)).tensor
      (refl _)).comp (associator _ _ _))))

end CrossingSquare

end CatLib
