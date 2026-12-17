/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:14:04 +08:00
-/
import CatLib.CategoryTheory.Abelian.SubobjectEquivalence

open CategoryTheory Limits CatLib

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.Faithful]

example (lift : ∀ {Y : D} {X : C} (i : Y ⟶ F.obj X) [Mono i],
    ∃ (Z : C) (f : Z ⟶ X) (e : F.obj Z ≅ Y), e.hom ≫ i = F.map f) : F.Full :=
  full_of_liftsSubobjects F lift

example [PreservesFiniteColimits F] (dom : IsDominant F)
    (lift : ∀ {Y : D} {X : C} (i : Y ⟶ F.obj X) [Mono i],
      ∃ (Z : C) (f : Z ⟶ X) (e : F.obj Z ≅ Y), e.hom ≫ i = F.map f) :
    F.IsEquivalence :=
  isEquivalence_of_dominant_of_liftsSubobjects F dom lift

#check CatLib.LiftsSubobjects
#check CatLib.isEquivalence_of_dominant_of_liftsSubobjects
#print axioms CatLib.full_of_liftsSubobjects
#print axioms CatLib.essImage_of_epi_of_liftsSubobjects
#print axioms CatLib.isEquivalence_of_dominant_of_liftsSubobjects
