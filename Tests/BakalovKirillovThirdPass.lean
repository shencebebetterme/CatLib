/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:08:12 +08:00
-/
import CatLib.LieTheory.KZCurvature
import CatLib.LieTheory.HighestWeight.ClebschGordan
import CatLib.HopfAlgebra.Quantum.WeylVectorPivot
import CatLib.ModularFunctor.PuncturedTorus
import CatLib.Modular.LevelFourier
import CatLib.Modular.VerlindePresentation
import CatLib.Models.GradedVec.Twist.DoubleTransport
import CatLib.TensorCategory.Ribbon.NegligibleIdeal
import CatLib.CategoryTheory.Monoidal.Duality.WeakContraction
import CatLib.CategoryTheory.Monoidal.Duality.UnitChannel
import CatLib.ModularFunctor.SewingMatrices
import CatLib.ModularFunctor.SewingCoherence
import CatLib.ConformalBlocks.TangentCoordinates
import CatLib.ConformalBlocks.CentralCharge
import CatLib.Models.VerlindeTwo.ThreePoint
import CatLib.ConformalBlocks.CoinvariantBaseChange
import CatLib.ConformalBlocks.PrincipalParts

/-! # Clients of the Bakalov–Kirillov proof modules -/

open CatLib CategoryTheory MonoidalCategory

open LieTheory.RankOne in
example : string 2 * string 3 = string 1 + string 3 + string 5 := by
  rw [clebsch_gordan (by decide : (2 : ℕ) ≤ 3)]
  simp [Finset.sum_range_succ]

-- Moving a spin-one line to infinity gives the vector channel of two spinors.
open SlTwo.SU2 VerlindeTwo Weight in
example :
    Module.finrank ℂ (𝟙_ (SlTwo.SU2 2) ⟶
      (line 2 (highestEquiv spin) ⊗ line 2 (highestEquiv spin)) ⊗
        (line 2 (highestEquiv vector))ᘁ) = 1 := by
  rw [threePoint_rank, channel_rank]
  decide

open ConformalBlocks in
example (x : Fin 3 → ℂ) (n : Fin 3 → ℤ) :
    tangentCoordinates (tangentShift n x) = tangentCoordinates x :=
  (tangentCoordinates_fiber _ _).mpr ⟨n, rfl⟩

#print axioms LieTheory.KZ.curvature_zero
#print axioms QuantumGroup.twoRho_on_weight
#print axioms TwistedDouble.orientedS_transport
#print axioms TwistedDouble.dual_fluxClass
#print axioms ModularFunctor.punctured_torus
#print axioms negligibleObject_iff_trace_id
#print axioms negligibleObject_biproduct_iff
#print axioms AlternatingFourier.levelNormalizedMatrix
#print axioms VerlindePresentation.quotient
#print axioms ModularFunctor.twoPointSupport_counterexample
#print axioms ModularFunctor.Sewing.flatten_unique
#print axioms WeakRigidity.rigid_iff_all_unitChannels
#print axioms rigidOfCompositionSewing
#print axioms ConformalBlocks.charge_of_surgery
#print axioms ConformalBlocks.ellipticCoordinate_pole_not_mem
#print axioms ConformalBlocks.normalizedBlockBaseChange
