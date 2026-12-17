/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:09:29 +08:00
-/
import CatLib.HopfAlgebra.SkewPrimitiveNaturality

open CatLib GrouplikeExtension

variable {k : Type*} [Field k] {A B : Type*} [AddCommGroup A] [Module k A] [Coalgebra k A]
  [AddCommGroup B] [Module k B] [Coalgebra k B] (f : A →ₗc[k] B) (g h : GroupLike k A)

example (E : GrouplikeExtension g h) :
    mapYoneda f g h E.yonedaClass = (E.corestrict f).yonedaClass :=
  E.mapYoneda_yonedaClass f

example (x : Parameters g h) :
    mapYoneda f g h (skewPrimitiveEquiv g h x) =
      skewPrimitiveEquiv (mapGroupLike f g) (mapGroupLike f h) (mapParameters f g h x) :=
  skewPrimitiveEquiv_naturality f x

#check RightCoaction.corestrict
#check GrouplikeExtension.mapYoneda_yonedaClass
#check GrouplikeExtension.skewPrimitiveEquiv_naturality
#print axioms RightCoaction.corestrict
#print axioms GrouplikeExtension.mapYoneda_yonedaClass
#print axioms GrouplikeExtension.skewPrimitiveEquiv_naturality
#print axioms GrouplikeExtension.skewPrimitiveEquiv_corestrict
