/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:12:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Splits
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The action on three adjacent inputs
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
variable (s : Aut (three (ofMonoidal C) (𝟭 C)))
variable (X : Diagram C I) {i j k l m : I} (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) (d : l ≤ m)

def onTriple : X.edge ((a.trans b).trans c) ⟶ X.edge ((a.trans b).trans c) :=
  (mul3 X a b c).inv ≫ s.asIso.hom.app ((X.edge a,X.edge b),X.edge c) ≫ (mul3 X a b c).hom

@[reassoc] theorem triple_spec :
    (mul3 X a b c).hom ≫ onTriple s X a b c =
      s.asIso.hom.app ((X.edge a,X.edge b),X.edge c) ≫ (mul3 X a b c).hom := by
  rw [onTriple, Iso.hom_inv_id_assoc]

theorem image_triple :
    (mul3 (image (𝟭 C) X) a b c).inv ≫ s.asIso.hom.app ((X.edge a,X.edge b),X.edge c) ≫
      (mul3 (image (𝟭 C) X) a b c).hom = onTriple s X a b c := by
  erw [image_id_mul3]
  rfl

variable {T U : C} (f : T ⟶ U) (V W : C)

@[reassoc] theorem triple_left :
    f ▷ V ▷ W ≫ s.asIso.hom.app ((U,V),W) =
      s.asIso.hom.app ((T,V),W) ≫ f ▷ V ▷ W := by
  have h := s.asIso.hom.naturality (show ((T,V),W) ⟶ ((U,V),W) from ((f,𝟙 _),𝟙 _))
  change ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) ≫ _ = _ ≫ ((f ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 W) at h
  erw [tensorHom_id, tensorHom_id] at h
  exact h

@[reassoc] theorem triple_middle :
    (V ◁ f) ▷ W ≫ s.asIso.hom.app ((V,U),W) =
      s.asIso.hom.app ((V,T),W) ≫ (V ◁ f) ▷ W := by
  have h := s.asIso.hom.naturality (show ((V,T),W) ⟶ ((V,U),W) from ((𝟙 _,f),𝟙 _))
  change ((𝟙 V ⊗ₘ f) ⊗ₘ 𝟙 W) ≫ _ = _ ≫ ((𝟙 V ⊗ₘ f) ⊗ₘ 𝟙 W) at h
  erw [id_tensorHom, tensorHom_id] at h
  exact h

@[reassoc] theorem triple_right :
    (V ⊗ W) ◁ f ≫ s.asIso.hom.app ((V,W),U) =
      s.asIso.hom.app ((V,W),T) ≫ (V ⊗ W) ◁ f := by
  have h := s.asIso.hom.naturality (show ((V,W),T) ⟶ ((V,W),U) from ((𝟙 _,𝟙 _),f))
  change ((𝟙 V ⊗ₘ 𝟙 W) ⊗ₘ f) ≫ _ = _ ≫ ((𝟙 V ⊗ₘ 𝟙 W) ⊗ₘ f) at h
  erw [tensorHom_id, id_whiskerRight, id_tensorHom] at h
  exact h

end Low

end CatLib.TensorNerve
