/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:03:17 +08:00
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Algebra.CharP.Algebra

/-! # A separable element in terms of a single characteristic power -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
open IntermediateField
variable {K L R : Type} [Field K] [Field L] [Algebra K L]
    {p : ℕ} [Fact p.Prime] [CharP K p]

theorem recover (x : L) (sep : IsSeparable K x) (n : ℕ) :
    ∃ P : Polynomial K, aeval (x^(p^n)) P = x := by
  let a := x^(p^n)
  let F := adjoin K {a}
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K _).injective p
  have m : x ∈ (algebraMap F L).range := by
    rw [← minpoly.natDegree_eq_one_iff,
      ← natSepDegree_eq_natDegree_of_separable _ (sep.tower_top F),
      minpoly.natSepDegree_eq_one_iff_pow_mem p]
    exact ⟨n,⟨a,mem_adjoin_simple_self K a⟩,rfl⟩
  have z : x ∈ F.toSubalgebra := by
    obtain ⟨b,e⟩ := m
    exact e ▸ b.property
  have alg : IsAlgebraic K a := sep.isIntegral.isAlgebraic.pow _
  rw [show F.toSubalgebra = _ from adjoin_simple_toSubalgebra_of_isAlgebraic alg,
    Algebra.adjoin_singleton_eq_range_aeval] at z
  exact z

variable [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
  [Algebra R L] [IsScalarTower R K L]

theorem clear (x : L) (sep : IsSeparable K x) (n : ℕ) :
    ∃ (b : R) (P : R[X]), b ≠ 0 ∧
      aeval (x^(p^n)) P = algebraMap R L b ^ (p^n) * x := by
  obtain ⟨Q,hQ⟩ := recover (p := p) x sep n
  obtain ⟨b,hb,e⟩ := IsLocalization.integerNormalization_spec R⁰ Q
  let P := IsLocalization.integerNormalization R⁰ Q
  have spec : aeval (x^(p^n)) P = algebraMap R L b * x := by
    rw [← aeval_map_algebraMap K,show P.map (algebraMap R K) = b • Q from e,
      ← IsScalarTower.algebraMap_smul K b Q,map_smul,hQ,Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨b,C (b^(p^n-1)) * P,nonZeroDivisors.ne_zero hb,?_⟩
  rw [map_mul,aeval_C,spec,map_pow,← mul_assoc,← pow_succ,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero))]

end CatLib.Frobenius.External.Companion.Affine.Jets
