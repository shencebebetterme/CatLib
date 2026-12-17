/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:33:07 +08:00
-/
import CatLib.HopfAlgebra.YetterDrinfeld.LeftComodule

open CategoryTheory MonoidalCategory CatLib
open scoped TensorProduct ModuleCat

#check Coopposite.equiv
#check Coopposite.comul_equiv
#check Coopposite.counit_of
#check Coopposite.hopfAlgebra
#check Coopposite.antipode_bijective
#check Coopposite.antipode_of
#check LeftCoaction.cooppositeEquiv
#check LeftCoaction.underlyingEquiv_leftCoact
#check FiniteRightComodule.leftCoaction
#check FiniteRightComodule.map_leftCoact
#check FiniteRightComodule.leftHomMk
#check FiniteRightComodule.leftIsoMk
#check LeftCoaction.combine_tmul
#check FiniteRightComodule.tensor_leftCoact
#check FiniteRightComodule.tensorEquiv_leftCoact
#check FiniteRightComodule.unit_leftCoact
#check leftComoduleTensorCategory

noncomputable section
universe u v

example (k : Type u) (K : Type v) [Field k] [Ring K] [Bialgebra k K] :
    Bialgebra k (Coopposite K) := inferInstance

example {k : Type u} {K : Type v} [Field k] [Ring K] [HopfAlgebra k K]
    (h : HasBijectiveAntipode k K) :
    letI := Coopposite.hopfAlgebra h
    HasBijectiveAntipode k (Coopposite K) :=
  Coopposite.antipode_bijective h

variable {k K : Type u} [Field k] [Ring K] [HopfAlgebra k K]
    (X Y : FiniteRightComodule k (Coopposite K))

example (h : HasBijectiveAntipode k K) :
    TensorCategory k (FiniteRightComodule k (Coopposite K)) :=
  leftComoduleTensorCategory h

example : LeftCoaction k K (X ⊗ Y).obj := (X ⊗ Y).leftCoaction

example (f : X ⟶ Y) (x : X.obj) :
    (FiniteRightComodule.linear f).lTensor K (X.leftCoaction.coact x) =
      Y.leftCoaction.coact (FiniteRightComodule.linear f x) :=
  FiniteRightComodule.map_leftCoact f x

#print axioms CatLib.Coopposite.coalgebra
#print axioms CatLib.Coopposite.bialgebra
#print axioms CatLib.Coopposite.hopfAlgebra
#print axioms CatLib.Coopposite.antipode_bijective
#print axioms CatLib.LeftCoaction.cooppositeEquiv
#print axioms CatLib.LeftCoaction.underlyingEquiv_leftCoact
#print axioms CatLib.FiniteRightComodule.map_leftCoact
#print axioms CatLib.FiniteRightComodule.leftHomMk
#print axioms CatLib.FiniteRightComodule.tensor_leftCoact
#print axioms CatLib.FiniteRightComodule.tensorEquiv_leftCoact
#print axioms CatLib.FiniteRightComodule.unit_leftCoact
#print axioms CatLib.leftComoduleTensorCategory
