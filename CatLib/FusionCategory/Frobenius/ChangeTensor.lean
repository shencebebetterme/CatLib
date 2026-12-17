/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:51:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorFunctor

/-! # Tensor comparisons after descent and a change of representatives -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ExteriorFunctor
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {D R C E : Type*} [Category* D] [Category* R] [Category* C] [Category* E]
    [MonoidalCategory D] [MonoidalCategory R] [MonoidalCategory C] [MonoidalCategory E]
    (S : D ⥤ R) (T : C ⥤ E) (F : D ⥤ C) (G : R ⥤ E)
    [S.Monoidal] [T.Monoidal] [F.Monoidal] [G.Monoidal]
    (e : S ⋙ G ≅ F ⋙ T) [e.hom.IsMonoidal]

theorem change_tensor {X Y Z : D} {A B : C} (f : X ⊗ Y ⟶ Z)
    (a : F.obj X ⟶ A) (b : F.obj Y ⟶ B) (c : F.obj Z ⟶ A ⊗ B)
    (h : μ F X Y ≫ F.map f ≫ c = a ⊗ₘ b) :
    μ G (S.obj X) (S.obj Y) ≫ G.map (μ S X Y ≫ S.map f) ≫ e.hom.app Z ≫ T.map c =
      ((e.hom.app X ≫ T.map a) ⊗ₘ (e.hom.app Y ≫ T.map b)) ≫ μ T A B := by
  have hμ := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  have hf := e.hom.naturality f
  simp only [comp_μ,Functor.comp_map,Category.assoc] at hμ hf
  rw [G.map_comp,Category.assoc,← Category.assoc _ (e.hom.app Z),hf]
  simp only [Category.assoc]
  rw [reassoc_of% hμ]
  simp only [Category.assoc,← T.map_comp,h,← tensorHom_comp_tensorHom,μ_natural]

theorem change_unit {X : D} (f : 𝟙_ D ⟶ X) (a : F.obj X ⟶ 𝟙_ C)
    (h : ε F ≫ F.map f ≫ a = 𝟙 _) :
    ε G ≫ G.map (ε S ≫ S.map f) ≫ e.hom.app X ≫ T.map a = ε T := by
  have hε := NatTrans.IsMonoidal.unit (τ := e.hom)
  have hf := e.hom.naturality f
  simp only [comp_ε,Functor.comp_map,Category.assoc] at hε hf
  rw [G.map_comp,Category.assoc,← Category.assoc _ (e.hom.app X),hf]
  simp only [Category.assoc]
  rw [reassoc_of% hε]
  simp only [← T.map_comp,h,CategoryTheory.Functor.map_id,Category.comp_id]

end CatLib.Frobenius.ExteriorFunctor
