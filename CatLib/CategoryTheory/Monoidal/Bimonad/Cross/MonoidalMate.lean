/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:12:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.MonadMap
public import CatLib.CategoryTheory.Monoidal.Bimonad.Adjunction
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Monoidality of the mate of a triangle of right adjoints -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {D E : Type*} [Category.{v} D] [Category.{v} E]
    {F : C ⥤ D} {U : D ⥤ C} {G : C ⥤ E} {V : E ⥤ C}
    (a : F ⊣ U) (b : G ⊣ V) (K : D ⥤ E) (i : U ≅ K ⋙ V)
open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]
  [G.OplaxMonoidal] [V.Monoidal] [b.IsMonoidal]
  [K.Monoidal] [i.hom.IsMonoidal]

theorem mate_one :
    mate a b K i (𝟙_ C) ≫ K.map (η F) = η G ≫ ε K := by
  apply (b.homEquiv _ _).injective
  simp only [CategoryTheory.Adjunction.homEquiv_unit,V.map_comp,mate_unit_assoc,
    b.unit_app_unit_comp_map_η_assoc]
  erw [← i.hom.naturality, a.unit_app_unit_comp_map_η_assoc]
  exact NatTrans.IsMonoidal.unit (τ := i.hom)

theorem mate_tensor (X Y : C) :
    mate a b K i (X ⊗ Y) ≫ K.map (δ F X Y) =
      δ G X Y ≫ (mate a b K i X ⊗ₘ mate a b K i Y) ≫ μ K _ _ := by
  apply (b.homEquiv _ _).injective
  simp only [CategoryTheory.Adjunction.homEquiv_unit,V.map_comp,mate_unit_assoc,
    b.unit_app_tensor_comp_map_δ_assoc]
  erw [← i.hom.naturality,a.unit_app_tensor_comp_map_δ_assoc, NatTrans.IsMonoidal.tensor]
  rw [← μ_natural_assoc,tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,
    mate_unit,mate_unit]
  rfl

end CatLib.Bimonad.Cross
