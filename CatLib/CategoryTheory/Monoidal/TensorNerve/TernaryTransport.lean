/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:12:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Triple
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Conjugation along the edges of the pentagon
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
omit [MonoidalCategory D] [MonoidalCategory C] in
theorem through {P : Type*} [Category* P] {F : C ⥤ D} {K : P ⥤ D} (T : P ⥤ C)
    (e : K ≅ T ⋙ F) (a : Aut F) (Y : P) :
    (pull T e a).asIso.hom.app Y ≫ e.hom.app Y = e.hom.app Y ≫ a.asIso.hom.app (T.obj Y) := by
  erw [pull_hom, Category.assoc, Category.assoc, Iso.inv_hom_id_app, comp_id]

variable (s : Aut (three (ofMonoidal C) (𝟭 C))) (U V W Z : C)

@[reassoc] theorem ternary_middle :
    (face32 (ofMonoidal C) s).asIso.hom.app (((U,V),W),Z) ≫ (α_ U V W).hom ▷ Z =
      (α_ U V W).hom ▷ Z ≫ s.asIso.hom.app ((U,V ⊗ W),Z) := by
  have h := through (middleTwo (ofMonoidal C))
    (edge4 (original (ofMonoidal C)).val) s (((U,V),W),Z)
  change _ ≫ ((α_ U V W).hom ⊗ₘ 𝟙 Z) = ((α_ U V W).hom ⊗ₘ 𝟙 Z) ≫ _ at h
  erw [tensorHom_id] at h
  exact h

@[reassoc] theorem ternary_last :
    (face33 (ofMonoidal C) s).asIso.hom.app (((U,V),W),Z) ≫ (α_ (U ⊗ V) W Z).hom =
      (α_ (U ⊗ V) W Z).hom ≫ s.asIso.hom.app ((U,V),W ⊗ Z) :=
  through (lastTwo (ofMonoidal C)) (edge1 (original (ofMonoidal C)).val) s (((U,V),W),Z)

@[reassoc] theorem ternary_first :
    (face30 (ofMonoidal C) s).asIso.hom.app (((U,V),W),Z) ≫
      (α_ U V W).hom ▷ Z ≫ (α_ U (V ⊗ W) Z).hom =
      (α_ U V W).hom ▷ Z ≫ (α_ U (V ⊗ W) Z).hom ≫ U ◁ s.asIso.hom.app ((V,W),Z) := by
  let A := ofMonoidal C
  have h := through (F := (𝟭 C).prod (three A (𝟭 C)) ⋙ pair A) (split C)
    (edge4 (original A).val ≪≫ edge2 (original A).val)
    (addLeft A (three A (𝟭 C)) (𝟭 C) s) (((U,V),W),Z)
  change _ ≫ ((α_ U V W).hom ⊗ₘ 𝟙 Z) ≫ (α_ U (V ⊗ W) Z).hom =
    (((α_ U V W).hom ⊗ₘ 𝟙 Z) ≫ (α_ U (V ⊗ W) Z).hom) ≫ (𝟙 U ⊗ₘ s.asIso.hom.app ((V,W),Z)) at h
  erw [tensorHom_id, Category.assoc _ (α_ U (V ⊗ W) Z).hom, id_tensorHom] at h
  exact h

end Low

end CatLib.TensorNerve
