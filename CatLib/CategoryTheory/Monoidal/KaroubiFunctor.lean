/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:25:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KaroubiBraiding
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-! # Extending monoidal functors to idempotent completions -/

@[expose] public section
noncomputable section
namespace CatLib.KaroubiTensor
open CategoryTheory Idempotents MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]

local notation "G" => Functor.obj (functorExtension₂ C D) F

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem Restricts.map {P Q : Karoubi C} {f : P ⟶ Q} {a : P.X ⟶ Q.X} (h : Restricts f a) :
    Restricts ((G).map f) (F.map a) where
  left := by
    change F.map P.p ≫ F.map a = F.map f.f
    rw [← F.map_comp, h.left]
  right := by
    change F.map a ≫ F.map Q.p = F.map f.f
    rw [← F.map_comp, h.right]

theorem unit_comm :
    (𝟙_ (Karoubi D)).p ≫ ε F = ε F ≫ ((G).obj (𝟙_ (Karoubi C))).p := by
  change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 _)
  rw [F.map_id, Category.id_comp, Category.comp_id]

def unitIso : 𝟙_ _ ≅ (G).obj (𝟙_ _) := restrictIso _ _ (εIso F) (unit_comm F)

def tensorIso (P Q : Karoubi C) : (G).obj P ⊗ (G).obj Q ≅ (G).obj (P ⊗ Q) :=
  restrictIso _ _ (μIso F P.X Q.X) (μ_natural F P.p Q.p)

theorem unit_spec : Restricts (unitIso F).hom (ε F) := restrict_spec _ _ _ (unit_comm F)

theorem tensor_spec (P Q : Karoubi C) : Restricts (tensorIso F P Q).hom (μ F P.X Q.X) :=
  restrict_spec _ _ _ (μ_natural F P.p Q.p)

instance : (G).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := unitIso F
  μIso := tensorIso F
  μIso_hom_natural_left := fun f X =>
    ((((self f).map F).tensor (identity _)).comp (tensor_spec _ _ _)).eq
      ((tensor_spec _ _ _).comp (((self f).tensor (identity X)).map F))
      (by rw [tensorHom_id, tensorHom_id]; exact μ_natural_left F _ _)
  μIso_hom_natural_right := fun X f =>
    (((identity _).tensor ((self f).map F)).comp (tensor_spec _ _ _)).eq
      ((tensor_spec _ _ _).comp (((identity X).tensor (self f)).map F))
      (by rw [id_tensorHom, id_tensorHom]; exact μ_natural_right F _ _)
  associativity := fun X Y Z =>
    (((tensor_spec F X Y).tensor (identity _)).comp ((tensor_spec F (X ⊗ Y) Z).comp
      ((assoc X Y Z).map F))).eq
      ((assoc _ _ _).comp (((identity _).tensor (tensor_spec F Y Z)).comp
        (tensor_spec F X (Y ⊗ Z))))
      (by rw [tensorHom_id, id_tensorHom]; exact Functor.LaxMonoidal.associativity F _ _ _)
  left_unitality := fun X =>
    (left _).eq (((unit_spec F).tensor (identity _)).comp
      ((tensor_spec F _ X).comp ((left X).map F)))
      (by rw [tensorHom_id]; exact Functor.LaxMonoidal.left_unitality F _)
  right_unitality := fun X =>
    (right _).eq (((identity _).tensor (unit_spec F)).comp
      ((tensor_spec F X _).comp ((right X).map F)))
      (by rw [id_tensorHom]; exact Functor.LaxMonoidal.right_unitality F _) }

instance {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    [BraidedCategory A] [BraidedCategory B] (J : A ⥤ B) [J.Braided] :
    ((functorExtension₂ A B).obj J).Braided where
  braided X Y := ((tensor_spec J X Y).comp ((braid X Y).map J)).eq
    ((braid _ _).comp (tensor_spec J Y X)) (Functor.LaxBraided.braided (F := J) _ _)

end CatLib.KaroubiTensor
