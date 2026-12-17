/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:23:01 +08:00
-/
import CatLib.CategoryTheory.Abelian.ProductLength

/-! EGNO 7.3.4. The abelian categories and their morphisms can all have different universes. -/

open CategoryTheory CatLib
open scoped CatLib.AbelianProduct

universe u v w u' v'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]

example {S : ShortComplex C} {T : ShortComplex D} (hS : S.ShortExact) (hT : T.ShortExact) :
    (AbelianProduct.shortComplex S T).ShortExact :=
  AbelianProduct.shortExact hS hT

example {X : C} {Y : D} (s : ObjectCompositionSeries X) (t : ObjectCompositionSeries Y) :
    (s.prod t).length = s.length + t.length :=
  s.length_prod t

example {X : C} {Y : D} (hX : HasFiniteLength X) (hY : HasFiniteLength Y) :
    HasFiniteLength (X,Y) :=
  hX.prod hY

example (k : Type w) [Field k] [Linear k C] [Linear k D] [LocallyFinite k C] [LocallyFinite k D] :
    LocallyFinite k (C × D) := inferInstance

#print axioms CatLib.AbelianProduct.shortExact
#print axioms CatLib.AbelianProduct.simple_fst
#print axioms CatLib.AbelianProduct.simple_snd
#print axioms CatLib.ObjectCompositionSeries.length_prod
#print axioms CatLib.HasFiniteLength.prod
#print axioms CatLib.AbelianProduct.locallyFinite
