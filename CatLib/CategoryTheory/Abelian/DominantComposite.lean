/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 10:44:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientImage

/-! # Dominance and composition

A functor preserving monomorphisms and epimorphisms carries
subquotient presentations to subquotient presentations. This proves
stability of dominance under composition in an abelian target.
For equivalences neither additivity nor abelianness is necessary.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
variable {C E D : Type*} [Category* C] [Category* E] [Category* D]

theorem IsSubquotientOf.map {X Y : E} (h : IsSubquotientOf X Y) (G : E ⥤ D)
    [G.PreservesMonomorphisms] [G.PreservesEpimorphisms] :
    IsSubquotientOf (G.obj X) (G.obj Y) := by
  obtain ⟨S,i,p,mi,ep⟩ := h
  exact ⟨G.obj S,G.map i,G.map p,inferInstance,inferInstance⟩

theorem IsDominant.comp [Abelian D] {F : C ⥤ E} {G : E ⥤ D}
    [G.PreservesMonomorphisms] [G.PreservesEpimorphisms]
    (h : IsDominant F) (g : IsDominant G) : IsDominant (F ⋙ G) := by
  intro Z
  obtain ⟨Y,t⟩ := g Z
  obtain ⟨X,u⟩ := h Y
  exact ⟨X,t.trans (u.map G)⟩

theorem IsDominant.of_essSurj (F : C ⥤ D) [F.EssSurj] : IsDominant F := by
  intro Y
  exact ⟨F.objPreimage Y,Y,(F.objObjPreimageIso Y).inv,𝟙 Y,inferInstance,inferInstance⟩

theorem IsDominant.of_iso {F G : C ⥤ D} (h : IsDominant F) (e : F ≅ G) : IsDominant G := by
  intro Y
  obtain ⟨X,S,i,p,mi,ep⟩ := h Y
  exact ⟨X,S,i ≫ e.hom.app X,p,inferInstance,ep⟩

theorem IsDominant.of_comp {F : C ⥤ E} {G : E ⥤ D} (h : IsDominant (F ⋙ G)) :
    IsDominant G := by
  intro Y
  obtain ⟨X,t⟩ := h Y
  exact ⟨F.obj X,t⟩

theorem IsDominant.precomp_iff (F : C ⥤ E) [F.EssSurj] (G : E ⥤ D) :
    IsDominant (F ⋙ G) ↔ IsDominant G := by
  constructor
  · exact IsDominant.of_comp
  · intro h Y
    obtain ⟨X,S,i,p,mi,ep⟩ := h Y
    exact ⟨F.objPreimage X,S,i ≫ (G.mapIso (F.objObjPreimageIso X)).inv,p,inferInstance,ep⟩

/-- If the composite is dominant, so is the outer functor. -/
theorem IsDominant.of_comp_iso {F : C ⥤ E} {G : E ⥤ D} {H : C ⥤ D}
    (h : IsDominant H) (e : F ⋙ G ≅ H) : IsDominant G :=
  (h.of_iso e.symm).of_comp

/-- Postcomposition by an equivalence preserves dominance. -/
theorem IsDominant.comp_equivalence_iso {F : C ⥤ E} {G : E ⥤ D} {H : C ⥤ D}
    (h : IsDominant F) [G.IsEquivalence] (e : F ⋙ G ≅ H) : IsDominant H := by
  intro Y
  obtain ⟨X, S, i, p, hi, hp⟩ := h (G.objPreimage Y)
  exact ⟨X, G.obj S, G.map i ≫ e.hom.app X, G.map p ≫ (G.objObjPreimageIso Y).hom,
    inferInstance, inferInstance⟩

/-- An equivalent target can be used to test dominance. -/
theorem IsDominant.postcomp_iff_iso {F : C ⥤ E} {G : E ⥤ D} {H : C ⥤ D}
    [G.IsEquivalence] (e : F ⋙ G ≅ H) : IsDominant H ↔ IsDominant F := by
  constructor
  · intro h
    exact (h.of_iso e.symm).comp_equivalence_iso ((Functor.associator F G G.asEquivalence.inverse) ≪≫
      Functor.isoWhiskerLeft F G.asEquivalence.unitIso.symm ≪≫ F.rightUnitor)
  · exact fun h => h.comp_equivalence_iso e

end CatLib
