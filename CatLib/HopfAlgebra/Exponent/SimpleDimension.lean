/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:15:54 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Exponent.InvolutivePivot
public import CatLib.HopfAlgebra.QuantumDouble.NormalForm
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Center.DimensionComparison
public import CatLib.Modular.VerlindeOver

/-! # Dimensions of simple modules of a semisimple double in characteristic zero -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000

theorem dvd_of_ratio {K : Type*} [Field K] [CharZero K] {a b : ℕ} (hb : b ≠ 0)
    (h : IsIntegral ℤ ((a : K) / b)) : b ∣ a := by
  have int : IsIntegral ℤ ((a : ℚ) / b) :=
    (isIntegral_algebraMap_iff (B := K)).mp (by simpa using h)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  change (m : ℚ) = (a : ℚ) / b at hm
  have eq := (eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0)).mp hm
  have d : (b : ℤ) ∣ (a : ℤ) := ⟨m,by exact_mod_cast (eq.symm.trans (mul_comm (m : ℚ) b))⟩
  exact_mod_cast d

open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H
variable [CharZero k]
local notation "Z" => Center (C)
local notation "F" => QuantumDouble.fiber k H
local notation "B" => QuantumDouble.reconstructed k H
attribute [local instance] centerRigid
local instance : FusionCategory k (Z) := FusionCategory.center k (C)

/-- Evaluate a fiber endomorphism on each simple central object. -/
def blocks : B ≃ₗ[k] (∀ i : SimpleClass (Z), Module.End k i.rep.1.V) :=
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed (Z) k)
    (IsMultifusionCategory.semisimple (k := k)) (F) (F)
  (End.linearEquiv (X := F) (R := k)).trans <|
    e.trans (LinearEquiv.piCongrRight fun _ => ModuleCat.homLinearEquiv)

theorem sum_squares [Fintype (SimpleClass (Z))] :
    ∑ i : SimpleClass (Z), Module.finrank k i.rep.1.V ^ 2 = Module.finrank k H ^ 2 := by
  rw [← QuantumDouble.finrank_reconstructed, (blocks k H).finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_linearMap, pow_two]

/-- Etingof–Gelaki simple dimension divisibility, via integrality of modular codegrees. -/
theorem simple_dvd (h : (antipode k (A := H)) ^ 2 = 1) (i : SimpleClass (Z)) :
    Module.finrank k i.rep.1.V ∣ Module.finrank k H := by
  let : Finite (SimpleClass (Z)) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass (Z))
  let p := pivot k H h
  let r := ribbonCenterOfSpherical k p (pivot_spherical k H h)
  have hm : r.IsModular k := centerRibbon_isModular_over k p (pivot_spherical k H h)
  have e (j : SimpleClass (Z)) :
      ribbonSimpleDimensionOver k r j = (Module.finrank k j.rep.1.V : k) := by
    rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver,
      centerDimension_eq_pivotalDimension_over k p r (centerBraidingTwist_induced p)]
    exact pivot_dim k H h j.rep.1
  have nz := ribbonSimpleDimensionOver_ne_zero k r i
  rw [e] at nz
  have w := ribbonCodegree_isIntegral_over k r hm i
  simp_rw [e, ← Nat.cast_pow] at w
  rw [← Nat.cast_sum, sum_squares] at w
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (dvd_of_ratio (pow_ne_zero 2 (by exact_mod_cast nz)) w)

end CatLib.HopfExponent
