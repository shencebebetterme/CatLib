/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:36:56 +08:00
-/
module

import CatLib.TensorCategory.DavydovYetter.ModelExt

/-! # Exact adjunctions on extensions without projective or injective hypotheses -/

open CategoryTheory Abelian Limits
universe u v w x y z

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {D : Type x} [Category.{y} D] [Abelian D] [HasExt.{z} D]

section

variable {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

include a in
example [F.Full] [F.Faithful] (X Y : C) (n : ℕ) :
    Function.Bijective (F.mapExtAddHom X Y n) :=
  a.mapExt_bijective_of_isIso_unit X Y n

include a in
example [G.Full] [G.Faithful] (X Y : D) (n : ℕ) :
    Function.Bijective (G.mapExtAddHom X Y n) :=
  a.mapExt_bijective_of_isIso_counit X Y n

end

example (e : C ≌ D) (k : Type*) [CommRing k] [Linear k C] [Linear k D]
    [e.functor.Additive] [e.functor.Linear k] {X Y Z : C} {m n : ℕ}
    (f : Ext.{w} X Y m) (g : Ext.{w} Y Z n) :
    e.mapExtLinearEquiv k X Z (m+n) (f.comp g rfl) =
      (e.mapExtLinearEquiv k X Y m f).comp (e.mapExtLinearEquiv k Y Z n g) rfl :=
  Ext.mapExactFunctor_comp ..

#print axioms CategoryTheory.Adjunction.mapExt_bijective_of_isIso_unit
#print axioms CategoryTheory.Adjunction.mapExt_bijective_of_isIso_counit
#print axioms CatLib.DavydovYetter.Bar.modelExtEquiv_preserves
