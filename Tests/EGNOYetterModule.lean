/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:45:49 +08:00
-/
import CatLib.HopfAlgebra.YetterDrinfeld.Monoidal

open CatLib CategoryTheory MonoidalCategory
open scoped ModuleCat TensorProduct
open CatLib.YetterDrinfeldModule

universe u
variable (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] (h : HasBijectiveAntipode k K)
local notation "Y" => YetterDrinfeldModule k K
local notation "C" => FiniteRightComodule k (Coopposite K)

#check YetterDrinfeldModule
#check YetterDrinfeldModule.Hom.comm
#check fromCenterFullyFaithful
#check toCenter
#check equivalence
#check gamma_toCenter
#check monoidalCategory
#check equivalence_isMonoidal
#check monoidalLinear
#check tensorEquivalence
#check tensor_ρ_apply
#check tensor_leftCoact
#check unit_ρ_apply
#check unit_leftCoact

noncomputable example : Linear k Y := inferInstance
example (X W : Y) : FiniteDimensional k (X ⟶ W) := inferInstance
example : (fromCenter k K).Full := inferInstance
example : (fromCenter k K).Faithful := inferInstance
example : (fromCenter k K).Linear k := inferInstance
example : (toCenter k K h).Linear k := inferInstance

example :
    letI := monoidalCategory k K h
    ∃ E : Center C ≌ Y, E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  tensorEquivalence k K h

example (X W : Y) (a : K) (x : X.comodule.obj) (w : W.comodule.obj) :
    letI := monoidalCategory k K h
    FiniteRightComodule.tensorEquiv X.comodule W.comodule
        ((X ⊗ W).ρ a ((FiniteRightComodule.tensorEquiv X.comodule W.comodule).symm (x ⊗ₜ[k] w))) =
      TensorProduct.map (X.ρ.toLinearMap.flip x) (W.ρ.toLinearMap.flip w)
        (Coalgebra.comul (R := k) a) :=
  tensor_ρ_apply k K h X W a x w

#print axioms CatLib.YetterDrinfeldModule.fromCenterFullyFaithful
#print axioms CatLib.YetterDrinfeldModule.equivalence
#print axioms CatLib.YetterDrinfeldModule.equivalence_isMonoidal
#print axioms CatLib.YetterDrinfeldModule.tensorEquivalence
#print axioms CatLib.YetterDrinfeldModule.monoidalLinear
#print axioms CatLib.YetterDrinfeldModule.tensor_ρ_apply
#print axioms CatLib.YetterDrinfeldModule.tensor_leftCoact
#print axioms CatLib.YetterDrinfeldModule.unit_ρ_apply
#print axioms CatLib.YetterDrinfeldModule.unit_leftCoact
