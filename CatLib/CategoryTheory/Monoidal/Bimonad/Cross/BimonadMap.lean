/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:13:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.MonoidalMate

/-! # Bimonad maps induced by monoidal triangles -/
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

structure IsBimonadHom {T P : Monad C} [IsBimonad T] [IsBimonad P] (f : T ⟶ P) : Prop where
  unit : f.app (𝟙_ C) ≫ η P.toFunctor = η T.toFunctor
  tensor : ∀ X Y, f.app (X ⊗ Y) ≫ δ P.toFunctor X Y =
    δ T.toFunctor X Y ≫ (f.app X ⊗ₘ f.app Y)

theorem IsBimonadHom.comp {T P R : Monad C} [IsBimonad T] [IsBimonad P] [IsBimonad R]
    {f : T ⟶ P} {g : P ⟶ R} (h : IsBimonadHom f) (k : IsBimonadHom g) :
    IsBimonadHom (f ≫ g) where
  unit := by
    change (f.app _ ≫ g.app _) ≫ _ = _
    rw [assoc,k.unit,h.unit]
  tensor X Y := by
    change (f.app _ ≫ g.app _) ≫ _ = _ ≫ ((f.app _ ≫ g.app _) ⊗ₘ (f.app _ ≫ g.app _))
    rw [assoc,k.tensor,← assoc,h.tensor,assoc,tensorHom_comp_tensorHom]

theorem transform_unit :
    transform a b K i (𝟙_ C) ≫ U.map (η F) = V.map (η G) ≫ η V ≫ ε U := by
  rw [← cancel_mono (i.hom.app (𝟙_ D)),assoc,i.hom.naturality,transform_hom_assoc,
    Functor.comp_map,← V.map_comp,mate_one,V.map_comp,assoc,assoc,
    NatTrans.IsMonoidal.unit,comp_ε,η_ε_assoc]

theorem transform_tensor (X Y : C) :
    transform a b K i (X ⊗ Y) ≫ U.map (δ F X Y) =
      V.map (δ G X Y) ≫ δ V _ _ ≫ (transform a b K i X ⊗ₘ transform a b K i Y) ≫ μ U _ _ := by
  rw [← cancel_mono (i.hom.app (F.obj X ⊗ F.obj Y)),assoc,i.hom.naturality,
    transform_hom_assoc,Functor.comp_map,← V.map_comp,mate_tensor,V.map_comp,V.map_comp]
  simp only [assoc,NatTrans.IsMonoidal.tensor,comp_μ,tensorHom_comp_tensorHom_assoc,
    transform_hom,μ_natural_assoc,δ_μ_assoc]

theorem bimonadMap : IsBimonadHom (monadMap a b K i) where
  unit := by
    change transform a b K i _ ≫ U.map (η F) ≫ η U = V.map (η G) ≫ η V
    rw [← assoc,transform_unit,assoc,assoc,ε_η,comp_id]
  tensor X Y := by
    change transform a b K i _ ≫ U.map (δ F X Y) ≫ δ U _ _ =
      (V.map (δ G X Y) ≫ δ V _ _) ≫ (transform a b K i X ⊗ₘ transform a b K i Y)
    rw [← assoc,transform_tensor,assoc,assoc,assoc,μ_δ,comp_id,assoc]

end CatLib.Bimonad.Cross
