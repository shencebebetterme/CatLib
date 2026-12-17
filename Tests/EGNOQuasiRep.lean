/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:39:48 +08:00
-/
import CatLib.HopfAlgebra.QuasiRep.RingCategory

/-! EGNO §5.12. The representation category of a quasi-bialgebra and the forgetful functor. -/

open CategoryTheory MonoidalCategory CatLib
open scoped TensorProduct

universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] (Q : QuasiBialgebra k H)

example : letI := Q.monoidalCategory
          letI := Q.monoidalPreadditive
          RingCategory k (FiniteModuleRep k H) :=
  Q.ringCategory

example : letI := Q.monoidalCategory
          Q.quasiFiberStructure.IsNormalized :=
  Q.quasiFiberStructure_isNormalized

example (X Y Z : FiniteModuleRep k H) (x : X.V) (y : Y.V) (z : Z.V) :
    letI := Q.monoidalCategory
    (α_ X Y Z).hom.hom.hom (x ⊗ₜ[k] y ⊗ₜ[k] z) =
      TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z)) Q.associator.val :=
  Q.associatorIso_hom_apply X Y Z x y z

#print axioms CatLib.QuasiBialgebra.tensor_ρ_apply_tmul
#print axioms CatLib.QuasiBialgebra.unit_ρ_apply
#print axioms CatLib.QuasiBialgebra.associator_comm
#print axioms CatLib.QuasiBialgebra.associatorIso_hom_apply
#print axioms CatLib.QuasiBialgebra.associatorIso_naturality
#print axioms CatLib.QuasiBialgebra.associatorIso_triangle
#print axioms CatLib.QuasiBialgebra.associatorIso_pentagon
#print axioms CatLib.QuasiBialgebra.monoidalCategory
#print axioms CatLib.QuasiBialgebra.quasiFiberStructure
#print axioms CatLib.QuasiBialgebra.quasiFiberStructure_isNormalized
#print axioms CatLib.QuasiBialgebra.ringCategory
