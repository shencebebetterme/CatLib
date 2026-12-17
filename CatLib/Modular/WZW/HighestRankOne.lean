/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:03:32 +08:00
-/
module

public import CatLib.Modular.WZW.HighestStraightening
public import CatLib.Modular.WZW.Realizable
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningRankOne

/-! # The WZW highest quotient in type A₁

At every level the universal cyclic module for the label `m` is finite,
simple and has the `m+1` divided lowering vectors as a basis. Its integral
grading has degrees `m,m-2,…,-m`.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
local notation "A₁" => DynkinType.A 1 le_rfl
variable {k : ℕ} (a : Weight A₁ k)

/-- The actual cyclic quotient with the proved finiteness bundled. -/
def highestRep_A1 : (A₁).Representations k :=
  rankOneRep _ _ 0 (a.coord_factorial_ne_zero 0)

theorem highestRep_A1_asModuleRep : a.highestRep_A1.asModuleRep = a.highestQuotient := rfl

instance simple_highestRep_A1 : Simple a.highestRep_A1 :=
  rankOne_simple _ _ 0 (a.coord_factorial_ne_zero 0) a.highestVector_ne_zero_A

theorem finrank_highestQuotient_A1 : Module.finrank ℂ a.highestQuotient.V = a.val 0 + 1 :=
  rankOne_finrank _ _ 0 (a.coord_factorial_ne_zero 0) a.highestVector_ne_zero_A

/-- The divided lowering basis with its integral grading. -/
def highestModule_A1 : (A₁).WeightModules k where
  obj := a.highestRep_A1
  Index := Fin (a.val 0 + 1)
  p := rankOneWeightBasis _ _ 0 (a.coord_factorial_ne_zero 0) a.highestVector_ne_zero_A

instance simple_highestModule_A1 : Simple a.highestModule_A1 := by
  let : Simple ((WeightModule.forget _).obj a.highestModule_A1) := a.simple_highestRep_A1
  exact (WeightModule.forget _).simple_of_simple_obj _

theorem highestModule_A1_degree (j : Fin (a.val 0 + 1)) (i : Fin 1) :
    a.highestModule_A1.p.degree j i = a.val i - (j.val : ℤ) * 2 := rfl

theorem highestModule_A1_basis (j : Fin (a.val 0 + 1)) :
    a.highestModule_A1.p.basis j =
      a.highestQuotient.ρ (dp ((A₁).quantumDatum k) .neg 0 j.val) a.highestVector :=
  rankOneBasis_apply _ _ 0 (a.coord_factorial_ne_zero 0) a.highestVector_ne_zero_A j

theorem highestModule_A1_highest :
    GradedHighest a.val a.highestModule_A1 a.highestVector := by
  refine ⟨rankOneRep_highest _ _ 0 (a.coord_factorial_ne_zero 0),
    a.highestVector_ne_zero_A, ?_⟩
  have h : a.highestModule_A1.p.basis (0 : Fin (a.val 0+1)) = a.highestVector := by
    rw [a.highestModule_A1_basis, Fin.val_zero, dp_zero, map_one, Module.End.one_apply]
  rw [← h, WeightBasis.proj_basis, ite_eq_left]
  funext i
  rw [a.highestModule_A1_degree, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero]

end CatLib.WZW.Weight
