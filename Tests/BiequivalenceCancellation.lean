/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:57:15 +08:00
-/
module

import CatLib.TwoCategory.Classification.Sections.Equivalences
import CatLib.TwoCategory.Structural.Dimension.Translate

/-! # Biequivalence tests across object and hom universes -/

open CategoryTheory Bicategory CatLib.TwoCategory
open scoped Pseudofunctor.StrongTrans

variable {A B C D : Type*} [Bicategory A] [Bicategory B] [Bicategory C] [Bicategory D]
  {F : A ⥤ᵖ B} {G : B ⥤ᵖ C} {H : C ⥤ᵖ D}

example (h : IsBiequivalence (F.comp G)) (k : IsBiequivalence (G.comp H)) :
    IsBiequivalence F ∧ IsBiequivalence G ∧ IsBiequivalence H ∧
      IsBiequivalence ((F.comp G).comp H) :=
  h.two_of_six k

example (h : IsBiequivalence (F.comp G)) (k : ∀ i j, (G.mapFunctor i j).IsEquivalence) :
    IsBiequivalence F :=
  h.of_comp_local k

example {K : A ⥤ᵖ B} (h : IsBiequivalence F) (e : Bicategory.Equivalence F K) :
    IsBiequivalence K :=
  (IsBiequivalence.iff_of_equivalence e).mp h

example [Strict B] (M : Gray.MonoidStructure B) {a b : B} (e : Bicategory.Equivalence a b) :
    IsBiequivalence (Gray.leftTensor M a) ↔ IsBiequivalence (Gray.leftTensor M b) :=
  Gray.leftTensor_isBiequivalence_iff M e

section Strict

open CatLib.HigherCategory

universe w u
variable {k : Type w} [Field k] (X : LinearTwoCat.{w,u} k)

example : (LinearTwoFun.id X).IsEquivalence :=
  CoherentSections.isEquivalence_id X

example (x y z t : X) (U : (x ⟶ y) ⥤ (y ⟶ z)) (V : (y ⟶ z) ⥤ (z ⟶ t))
    (W : (z ⟶ t) ⥤ (t ⟶ x)) [(U ⋙ V).IsEquivalence] [(V ⋙ W).IsEquivalence] :
    V.IsEquivalence :=
  CoherentSections.isEquivalence_middle U V W

end Strict
