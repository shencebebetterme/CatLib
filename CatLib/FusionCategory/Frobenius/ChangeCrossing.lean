/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:10:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorFunctor

/-! # Transporting maps between two tensor products across a monoidal square -/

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

theorem transfer {X Y U V : D} (f : X ⊗ Y ⟶ U ⊗ V)
    (g : F.obj X ⊗ F.obj Y ⟶ F.obj U ⊗ F.obj V)
    (k : T.obj (F.obj X) ⊗ T.obj (F.obj Y) ⟶ T.obj (F.obj U) ⊗ T.obj (F.obj V))
    (hf : μ F X Y ≫ F.map f = g ≫ μ F U V)
    (hg : μ T (F.obj X) (F.obj Y) ≫ T.map g = k ≫ μ T (F.obj U) (F.obj V)) :
    μ G (S.obj X) (S.obj Y) ≫ G.map (μ S X Y ≫ S.map f ≫ δ S U V) ≫
      δ G (S.obj U) (S.obj V) ≫ (e.hom.app U ⊗ₘ e.hom.app V) =
    (e.hom.app X ⊗ₘ e.hom.app Y) ≫ k := by
  have a := NatTrans.IsMonoidal.tensor (τ := e.hom) X Y
  have b := NatTrans.IsMonoidal.tensor (τ := e.hom) U V
  have n := e.hom.naturality f
  simp only [comp_μ,Functor.comp_map,Category.assoc] at a b n
  apply (cancel_mono (μ T (F.obj U) (F.obj V))).mp
  apply (cancel_mono (T.map (μ F U V))).mp
  simp only [Category.assoc,Functor.map_comp]
  rw [← Category.assoc k,← hg,Category.assoc,← b,δ_μ_assoc,← G.map_comp_assoc (δ S U V),
    δ_μ,G.map_id,Category.id_comp,n,reassoc_of% a,← T.map_comp,hf,T.map_comp]

theorem inverse_transfer {X Y U V : D} (f : X ⊗ Y ≅ U ⊗ V)
    (g : F.obj X ⊗ F.obj Y ≅ F.obj U ⊗ F.obj V)
    (hf : μ F X Y ≫ F.map f.hom = g.hom ≫ μ F U V) :
    μ F U V ≫ F.map f.inv = g.inv ≫ μ F X Y := by
  apply (cancel_epi g.hom).mp
  rw [← Category.assoc,← hf,Category.assoc,← F.map_comp,Iso.hom_inv_id,F.map_id,
    Category.comp_id,Iso.hom_inv_id_assoc]

end CatLib.Frobenius.ExteriorFunctor
