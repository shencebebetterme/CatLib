/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:16:03 +08:00
-/
module

public import CatLib.Modular.WZW.CartanConjugation
public import CatLib.HopfAlgebra.Quantum.RootFactorRaising
public import CatLib.HopfAlgebra.Quantum.RootFactorLowering

/-! # Simple-root factors at WZW parameters

The first zero of the quantum factorial gives a uniform truncation in
the tensor square of the specialized algebra. Its action agrees with
the unipotent operator defined using the weight bounds of each module.
It intertwines the two coproduct formulas at the chosen simple root.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ) (i : Fin t.rank)
local notation "D" => t.quantumDatum k
local notation "S" => t.restricted k
local notation "Kp" => specialize (D) (torus (D) i)
local notation "Km" => specialize (D) (torusInv (D) i)
local notation "E₁" => dp (D) Half.pos i 1
local notation "F₁" => dp (D) Half.neg i 1

theorem rootCoefficient_zero {n : ℕ} (hn : t.rootOrder k i ≤ n) :
    WeightModule.RootSeries.coefficient (D) i n = 0 := by
  rw [WeightModule.RootSeries.coefficient, (t.quantumFactorial_eq_zero_iff k i n).mpr hn, mul_zero]

/-- A universal tensor element for the unipotent factor at a single node. -/
def rootFactor : (S) ⊗[ℂ] (S) := RootFactor.partialSum (D) i (t.rootOrder k i)

/-- The two coproduct expressions obtained before applying the Cartan operator. -/
def twistedCoproduct : Half → (S) ⊗[ℂ] (S)
  | .pos => E₁ ⊗ₜ[ℂ] Km + (1 : S) ⊗ₜ[ℂ] E₁
  | .neg => F₁ ⊗ₜ[ℂ] (1 : S) + Kp ⊗ₜ[ℂ] F₁

theorem coproduct_raise :
    specializedCoproduct (D) E₁ = E₁ ⊗ₜ[ℂ] Kp + (1 : S) ⊗ₜ[ℂ] E₁ := by
  change specializedCoproduct (D) (generator (D) (.E i)) = _
  rw [coproduct_generator, delta, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one]
  simp only [E, K, fromOrdinary_gen]
  rfl

theorem coproduct_lower :
    specializedCoproduct (D) F₁ = F₁ ⊗ₜ[ℂ] (1 : S) + Km ⊗ₜ[ℂ] F₁ := by
  change specializedCoproduct (D) (generator (D) (.F i)) = _
  rw [coproduct_generator, delta, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one]
  simp only [F, Kinv, fromOrdinary_gen]
  rfl

/-- At a single node the simple-root series intertwines the ordinary
raising and lowering generators with the torus-adjusted coproducts. -/
theorem rootFactor_intertwines (s : Half) :
    t.rootFactor k i * specializedCoproduct (D) (dp (D) s i 1) =
      t.twistedCoproduct k i s * t.rootFactor k i := by
  cases s with
  | pos =>
    rw [coproduct_raise]
    exact RootFactor.partialSum_raising (D) i _ (t.rootCoefficient_zero k i le_rfl)
  | neg =>
    rw [coproduct_lower]
    exact RootFactor.partialSum_lowering (D) i _ (t.rootCoefficient_zero k i le_rfl)

variable (X Y : t.WeightModules k)
local notation "A" => X.obj.tensorAction Y.obj
local notation "V" => X.obj.V ⊗[ℂ] Y.obj.V

/-- The algebraic truncation agrees with the operator defined on each
pair of graded modules, regardless of the sizes of their weight bounds. -/
theorem rootFactor_action :
    (A) (t.rootFactor k i) = (X.simpleRootFactor Y i).toLinearMap := by
  let N := max (WeightModule.RootSeries.bound X Y i) (t.rootOrder k i)
  change _ = WeightModule.RootSeries.series X Y i (WeightModule.RootSeries.coefficient (D) i)
  rw [WeightModule.RootSeries.series_eq X Y i _ (show WeightModule.RootSeries.bound X Y i ≤ N from
    le_max_left _ _), rootFactor, RootFactor.partialSum, map_sum]
  simp only [RootFactor.term, map_smul, FiniteModuleRep.tensorAction_tmul,
    WeightModule.RootSeries.term]
  apply Finset.sum_subset (Finset.range_mono (show t.rootOrder k i ≤ N+1 from
    (le_max_right _ _).trans (Nat.le_succ N)))
  intro n _ hn
  rw [t.rootCoefficient_zero k i (not_lt.mp (fun h => hn (Finset.mem_range.mpr h))), zero_smul]

theorem simpleRootFactor_intertwines (s : Half) (z : V) :
    X.simpleRootFactor Y i
        ((FiniteModuleRep.tensor X.obj Y.obj).ρ (dp (D) s i 1) z) =
      (A) (t.twistedCoproduct k i s) (X.simpleRootFactor Y i z) := by
  have e := congrArg (A) (t.rootFactor_intertwines k i s)
  rw [map_mul, map_mul, t.rootFactor_action] at e
  exact LinearMap.congr_fun e z

end CatLib.WZW.DynkinType
