/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:44:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.PivotRecognition
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistPullback

/-! # Tensor equivalences transport the regular pivotal object in characteristic zero -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open HopfAlgebra Coalgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H

namespace Regular
open QuantumDouble
local notation "S" => antipode k (A := H)
local notation "s" => LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)
local notation "R" => regular k H

variable {K : Type u} [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]
    (E : FiniteModuleRep k H ≌ FiniteModuleRep k K) [E.functor.Monoidal] [E.functor.Linear k]

/-- An equivalence identifies the underlying functors to vector spaces
and transports the regular module. No semisimplicity is needed here. -/
theorem underlying :
    Nonempty (FiniteModuleRep.forget k H ≅ E.functor ⋙ FiniteModuleRep.forget k K) ∧
    Nonempty (E.functor.obj (regular k H) ≅ regular k K) := by
  let V : FiberFunctor k (FiniteModuleRep k H) := {
    F := E.functor ⋙ FiniteModuleRep.forget k K
    fiber := ⟨inferInstance,inferInstance,inferInstance,inferInstance, fun X =>
      (isFiberFunctor k K).finite (E.functor.obj X)⟩ }
  obtain ⟨J,i,_⟩ := BialgebraTwist.exists_fiber V
  let j : J.fiber.F ≅ E.functor ⋙ FiniteModuleRep.forget k K := i.symm
  let e := J.pullbackAlg E j
  let u : K ≃ₗ[k] (E.functor.obj (R)).V :=
    e.toLinearEquiv.trans (j.app (R)).toLinearEquiv
  refine ⟨⟨j⟩,⟨Iso.symm (FiniteModuleRep.isoMk u.toModuleIso ?_)⟩⟩
  intro a x
  change K at x
  change (j.hom.app (R)).hom (e (a*x)) = (E.functor.obj (R)).ρ a ((j.hom.app (R)).hom (e x))
  rw [map_mul]
  exact J.pullback_apply E j a (R) (e x)

variable [CharZero k] [IsSemisimpleRing H] [IsSemisimpleRing K]

variable (k H) in
theorem canonical_pair : bidualAutomorphism (pair k H).lift = 1 :=
  LinearEquiv.ext fun x => (bidual_value (k := k) (H := H) x).trans (square (k := k) (H := H) x)

/-- Shimizu, Proposition 5.10. The choice of fiber identification is obtained
from the equivalence itself. The characteristic-zero field need not split H or K. -/
theorem transport :
    Nonempty (image E.functor (pair k H) ≅ pair k K) := by
  obtain ⟨⟨i⟩,⟨e⟩⟩ := underlying E
  refine ⟨PivotalPair.isoMk e (lift_test (X := image E.functor (pair k H))
    (Y := pair k K) e ?_)⟩
  intro x
  rw [canonical_pair,canonical E.functor i _ (canonical_pair k H)]
  rfl

end Regular
end CatLib.HopfIndicator
