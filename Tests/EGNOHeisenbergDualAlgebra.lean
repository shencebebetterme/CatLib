/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:40:39 +08:00
-/
import CatLib.HopfAlgebra.Heisenberg.DualAlgebra

open CategoryTheory MonoidalCategory WithConv CatLib.FiniteModuleRep
open scoped TensorProduct MonObj

#check rightTranslation
#check dualAlgebra
#check dualEquiv
#check dualEquiv_action
#check dualEquiv_mul
#check dualEquiv_one

#print axioms rightTranslation
#print axioms dualAlgebra
#print axioms dualEquiv_action
#print axioms dualMul_comm_tmul
#print axioms dualMonObj
#print axioms dualEquiv_mul
#print axioms dualEquiv_one

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H]

noncomputable example : MonObj (dualAlgebra k H) := inferInstance

example (h : H) (x : (dualAlgebra k H).V) (a : H) :
    dualEquiv k H ((dualAlgebra k H).ρ h x) a = dualEquiv k H x (a * h) := by
  rw [dualEquiv_action]
  rfl

example (x y : (dualAlgebra k H).V) :
    dualEquiv k H (μ[dualAlgebra k H].hom.hom (x ⊗ₜ[k] y)) =
      (toConv (dualEquiv k H x) * toConv (dualEquiv k H y)).ofConv :=
  dualEquiv_mul k H x y

example : dualEquiv k H (η[dualAlgebra k H].hom.hom (1 : k)) = Coalgebra.counit (R := k) :=
  dualEquiv_one k H
