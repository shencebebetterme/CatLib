/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:59:56 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Action


/-! # Functoriality of the balanced product
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]

variable {M N X Y U V : ModuleObjects k K C}

def map (f : M ⟶ X) (g : N ⟶ Y) : tensor M N ⟶ tensor X Y :=
  ⟨desc (M := M) (N := N) ((hom f ⊗ₘ hom g) ≫ q X Y) (fun a => by
     rw [whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc,
       comm, comm, ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
       balance]),
    fun a => by
      apply (cancel_epi (q M N)).mp
      rw [q_action_assoc, q_desc, q_desc_assoc, assoc, q_action,
        whiskerRight_comp_tensorHom_assoc, comm, tensorHom_comp_whiskerRight_assoc]⟩

@[reassoc] theorem q_map (f : M ⟶ X) (g : N ⟶ Y) :
    q M N ≫ hom (map f g) = (hom f ⊗ₘ hom g) ≫ q X Y :=
  by simp only [map, hom, q_desc]

@[reassoc] theorem q_left (M : ModuleObjects k K C) (g : N ⟶ Y) :
    q M N ≫ hom (map (𝟙 M) g) = M.obj ◁ hom g ≫ q M Y := by
  rw [q_map, hom_id, id_tensorHom]

@[reassoc] theorem q_right (f : M ⟶ X) (N : ModuleObjects k K C) :
    q M N ≫ hom (map f (𝟙 N)) = hom f ▷ N.obj ≫ q X N := by
  rw [q_map, hom_id, tensorHom_id]

theorem hom_ext {f g : tensor M N ⟶ X}
    (h : q M N ≫ hom f = q M N ≫ hom g) : f = g :=
  ext ((cancel_epi (q M N)).mp h)

theorem id_map (M N : ModuleObjects k K C) : map (𝟙 M) (𝟙 N) = 𝟙 _ := by
  apply hom_ext
  rw [q_map, hom_id, hom_id, id_tensorHom_id, id_comp, hom_id, comp_id]

@[reassoc] theorem map_comp (f : M ⟶ X) (g : N ⟶ Y) (r : X ⟶ U) (s : Y ⟶ V) :
    map f g ≫ map r s = map (f ≫ r) (g ≫ s) := by
  apply hom_ext
  rw [hom_comp, q_map_assoc, q_map, q_map, hom_comp, hom_comp, tensorHom_comp_tensorHom_assoc]

theorem map_def (f : M ⟶ X) (g : N ⟶ Y) : map f g = map f (𝟙 N) ≫ map (𝟙 X) g := by
  rw [map_comp, comp_id, id_comp]

end CatLib.ModuleObjects.Balanced
