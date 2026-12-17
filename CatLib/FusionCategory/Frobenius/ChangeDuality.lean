/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:18:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorFunctor

/-! # Transporting cups and caps across a monoidal square -/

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

open Functor.OplaxMonoidal Functor.Monoidal

variable {X Y : D}

theorem transfer_cup (f : 𝟙_ D ⟶ X ⊗ Y) :
    ε G ≫ G.map (ε S ≫ S.map f ≫ δ S X Y) ≫
      δ G (S.obj X) (S.obj Y) ≫ (e.hom.app X ⊗ₘ e.hom.app Y) =
    ε T ≫ T.map (ε F ≫ F.map f ≫ δ F X Y) ≫ δ T (F.obj X) (F.obj Y) := by
  have a := NatTrans.IsMonoidal.unit (τ := e.hom)
  have b := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  have n := e.hom.naturality f
  simp only [comp_μ,comp_ε,Functor.comp_map,Category.assoc] at a b n
  apply (cancel_mono (μ T (F.obj X) (F.obj Y))).mp
  apply (cancel_mono (T.map (μ F X Y))).mp
  simp only [Category.assoc,Functor.map_comp]
  rw [δ_μ_assoc,← T.map_comp (δ F X Y),δ_μ,T.map_id,Category.comp_id,← b,
    δ_μ_assoc,← G.map_comp_assoc (δ S X Y),δ_μ,G.map_id,Category.id_comp,n,reassoc_of% a]

theorem transfer_cap (f : X ⊗ Y ⟶ 𝟙_ D) :
    μ G (S.obj X) (S.obj Y) ≫ G.map (μ S X Y ≫ S.map f ≫ η S) ≫ η G =
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ T (F.obj X) (F.obj Y) ≫
      T.map (μ F X Y ≫ F.map f ≫ η F) ≫ η T := by
  have a := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  have b := NatTrans.IsMonoidal.unit (τ := e.hom)
  have n := e.hom.naturality f
  simp only [comp_μ,comp_ε,Functor.comp_map,Category.assoc] at a b n
  apply (cancel_mono (ε T)).mp
  apply (cancel_mono (T.map (ε F))).mp
  simp only [Category.assoc,Functor.map_comp]
  rw [η_ε_assoc,← T.map_comp (η F),η_ε,T.map_id,Category.comp_id,← b,
    η_ε_assoc,← G.map_comp_assoc (η S),η_ε,G.map_id,Category.id_comp,n,reassoc_of% a]

end CatLib.Frobenius.ExteriorFunctor
