/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:20:16 +08:00
-/
module

public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! # Limits, colimits and pairing functors into a product category -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianProduct

open CategoryTheory Limits CategoryTheory.Prod
variable {C D : Type*} [Category* C] [Category* D] {J : Type*} [Category* J]

set_option backward.isDefEq.respectTransparency false

/-- The two projections jointly detect limiting cones. -/
def isLimit {F : J ⥤ C × D} {c : Cone F}
    (a : IsLimit ((fst C D).mapCone c)) (b : IsLimit ((snd C D).mapCone c)) :
    IsLimit c where
  lift s := ⟨a.lift ((fst C D).mapCone s), b.lift ((snd C D).mapCone s)⟩
  fac _ j := Prod.hom_ext (a.fac _ j) (b.fac _ j)
  uniq s m hm := Prod.hom_ext
    (a.uniq ((fst C D).mapCone s) m.1 fun j => congrArg _root_.Prod.fst (hm j))
    (b.uniq ((snd C D).mapCone s) m.2 fun j => congrArg _root_.Prod.snd (hm j))

/-- Limits are formed componentwise. -/
scoped instance hasLimitsOfShape [HasLimitsOfShape J C] [HasLimitsOfShape J D] :
    HasLimitsOfShape J (C × D) where
  has_limit F := by
    let A := F ⋙ fst C D
    let B := F ⋙ snd C D
    let c : Cone F := {
      pt := (limit A, limit B)
      π := {
        app j := ⟨limit.π A j, limit.π B j⟩
        naturality i j f := by
          exact Prod.hom_ext ((Category.id_comp _).trans (limit.w A f).symm)
            ((Category.id_comp _).trans (limit.w B f).symm) } }
    exact ⟨⟨c, isLimit (c := c) (limit.isLimit A) (limit.isLimit B)⟩⟩

/-- Pairing two functors preserving limits preserves limits of the same shape. -/
theorem preservesLimitsOfShape {E : Type*} [Category* E] (F : E ⥤ C) (G : E ⥤ D)
    [PreservesLimitsOfShape J F] [PreservesLimitsOfShape J G] :
    PreservesLimitsOfShape J (F.prod' G) where
  preservesLimit {_K} := ⟨fun {c} t =>
    ⟨isLimit (c := (F.prod' G).mapCone c) (isLimitOfPreserves F t)
      (isLimitOfPreserves G t)⟩⟩

/-- The two projections jointly detect colimiting cocones. -/
def isColimit {F : J ⥤ C × D} {c : Cocone F}
    (a : IsColimit ((fst C D).mapCocone c)) (b : IsColimit ((snd C D).mapCocone c)) :
    IsColimit c where
  desc s := ⟨a.desc ((fst C D).mapCocone s), b.desc ((snd C D).mapCocone s)⟩
  fac _ j := Prod.hom_ext (a.fac _ j) (b.fac _ j)
  uniq s m hm := Prod.hom_ext
    (a.uniq ((fst C D).mapCocone s) m.1 fun j => congrArg _root_.Prod.fst (hm j))
    (b.uniq ((snd C D).mapCocone s) m.2 fun j => congrArg _root_.Prod.snd (hm j))

/-- Colimits are formed componentwise. -/
scoped instance hasColimitsOfShape [HasColimitsOfShape J C] [HasColimitsOfShape J D] :
    HasColimitsOfShape J (C × D) where
  has_colimit F := by
    let A := F ⋙ fst C D
    let B := F ⋙ snd C D
    let c : Cocone F := {
      pt := (colimit A, colimit B)
      ι := {
        app j := ⟨colimit.ι A j, colimit.ι B j⟩
        naturality i j f := by
          exact Prod.hom_ext ((colimit.w A f).trans (Category.comp_id _).symm)
            ((colimit.w B f).trans (Category.comp_id _).symm) } }
    exact ⟨⟨c, isColimit (c := c) (colimit.isColimit A) (colimit.isColimit B)⟩⟩

/-- Pairing two functors preserving colimits preserves colimits of the same shape. -/
theorem preservesColimitsOfShape {E : Type*} [Category* E] (F : E ⥤ C) (G : E ⥤ D)
    [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (F.prod' G) where
  preservesColimit {_K} := ⟨fun {c} t =>
    ⟨isColimit (c := (F.prod' G).mapCocone c) (isColimitOfPreserves F t)
      (isColimitOfPreserves G t)⟩⟩

end CatLib.AbelianProduct
