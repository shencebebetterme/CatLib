/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:16:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.SimpleDimension
public import CatLib.HopfAlgebra.Exponent.Determinant.Drinfeld
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # The cubic bound for split semisimple Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

theorem double_involutive (h : (antipode k (A := H)) ^ 2 = 1) (x : B) :
    antipode k (antipode k x) = x := by
  have a (y : H) : antipode k (antipode k y) = y := DFunLike.congr_fun h y
  have b (p : D) : dualCopAntipode k H (dualCopAntipode k H p) = p := by
    apply WithConv.ext
    apply LinearMap.ext
    intro y
    have u := dualCopAntipode_apply_antipode k H (dualCopAntipode k H p) (antipode k y)
    rwa [a, dualCopAntipode_apply_antipode] at u
  obtain ⟨z,rfl⟩ := (orderedEquiv k H).surjective x
  induction z with
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]
  | tmul y p => simp [antipode_mul_antidistrib, a, b]

theorem drinfeld_central (h : (antipode k (A := H)) ^ 2 = 1) (x : B) :
    x * (U) = (U) * x := by
  have e := (q).antipode_sq_conjugate x
  rw [double_involutive k H h] at e
  exact (congrArg (fun z => z * (U)) e).trans (by simp [mul_assoc])

theorem block_power (h : (antipode k (A := H)) ^ 2 = 1)
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (π : B →ₐ[k] Module.End k V) (surj : Function.Surjective π)
    (dvd : Module.finrank k V ∣ Module.finrank k H) :
    π ((U) ^ (Module.finrank k H ^ 3)) = 1 := by
  have c : π (U) ∈ Set.center (Module.End k V) := by
    rw [Semigroup.mem_center_iff]
    intro z
    obtain ⟨x,rfl⟩ := surj z
    rw [← map_mul, ← map_mul, drinfeld_central k H h]
  obtain ⟨r,hr,e⟩ := Module.End.mem_center_iff.mp c
  have eq : π (U) = r • (1 : Module.End k V) := e
  have bound := Det.drinfeld_det k H π
  rw [eq, LinearMap.det_smul, map_one, mul_one] at bound
  have pow : r ^ (Module.finrank k H ^ 3) = 1 := by
    rw [← pow_mul] at bound
    have d : Module.finrank k V * Module.finrank k H ^ 2 ∣ Module.finrank k H ^ 3 := by
      rw [show Module.finrank k H ^ 3 = Module.finrank k H * Module.finrank k H ^ 2 by ring]
      exact Nat.mul_dvd_mul dvd dvd_rfl
    obtain ⟨m,hm⟩ := d
    rw [hm, pow_mul, bound, one_pow]
  rw [map_pow, eq, smul_pow, pow, one_smul, one_pow]

open CategoryTheory
variable [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H]
local notation "Z" => Center (FiniteModuleRep k H)

theorem cubic_split (h : (antipode k (A := H)) ^ 2 = 1) :
    exponent k H ∣ Module.finrank k H ^ 3 := by
  classical
  rw [exponent, orderOf_dvd_iff_pow_eq_one]
  apply (blocks k H).injective
  funext i
  let π := ((QuantumDouble.comparison k H).obj i.rep).ρ
  have eq (x : B) : blocks k H x i = π x := rfl
  have surj : Function.Surjective π := by
    intro f
    let g : ∀ j : SimpleClass (Z), Module.End k j.rep.1.V := Function.update 0 i f
    refine ⟨(blocks k H).symm g, ?_⟩
    rw [← eq, LinearEquiv.apply_symm_apply]
    exact Function.update_self ..
  rw [eq, eq, map_one]
  exact block_power k H h π surj (simple_dvd k H h i)

end CatLib.HopfExponent
