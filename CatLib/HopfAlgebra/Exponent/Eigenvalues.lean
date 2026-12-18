/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:28:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Determinant.Drinfeld
public import CatLib.HopfAlgebra.FiniteModuleRep.Block
public import CatLib.HopfAlgebra.QuantumDouble.AntipodeOrder
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Orders of central and Drinfeld eigenvalues in each block -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

open Module
local notation "Z" => Units.val (QuasitriangularStructure.centralDrinfeldUnit (q))
local notation "N" => finrank k H
set_option maxHeartbeats 800000

theorem central_power : (Z) ^ (N) = (U) ^ (2 * (N)) := by
  let u := (q).drinfeldUnit
  let z := (q).centralDrinfeldUnit
  have c : Commute z (u ^ 2) := Units.ext ((q).centralDrinfeldUnit_commutes _).eq
  have g : (u ^ 2)⁻¹ * z = (q).drinfeldG := by
    change (u ^ 2)⁻¹ * (u * _) = u⁻¹ * _
    rw [sq,mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have e := drinfeldG_pow_finrank k H
  rw [← g, c.symm.inv_left.mul_pow, inv_pow, inv_mul_eq_one, ← pow_mul] at e
  exact congrArg Units.val e.symm

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (π : reconstructed k H →ₐ[k] End k V)

theorem central_det : LinearMap.det (π (Z)) ^ ((N)^2) = 1 := by
  have e := congrArg (fun x => LinearMap.det (π x)) (central_power k H)
  rw [map_pow, map_pow, map_pow, map_pow] at e
  rw [sq, pow_mul, e, ← pow_mul, mul_assoc, ← sq, mul_comm 2, pow_mul, Det.drinfeld_det, one_pow]

variable [IsAlgClosed k]

theorem single_det {K W : Type*} [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : End K W) (r : K) (h : ∀ ν, f.HasEigenvalue ν → ν = r) :
    LinearMap.det f = r ^ finrank K W := by
  have s := IsAlgClosed.splits f.charpoly
  rw [End.det_eq_prod_roots_charpoly_of_splits s, (Multiset.eq_replicate_card
    (a := r) (s := f.charpoly.roots)).mpr (fun ν hv => h _ ((End.hasEigenvalue_iff_isRoot_charpoly ..).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero).mp hv))),
    Multiset.prod_replicate, ← s.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

open FiniteModuleRep
variable {X : FiniteModuleRep k (reconstructed k H)}

omit [IsAlgClosed k] in
theorem central_unique (i : CategoryTheory.Indecomposable X) {r : k}
    (e : (X.ρ (Z)).HasEigenvalue r) {ν : k} (h : (X.ρ (Z)).HasEigenvalue ν) : ν = r :=
  eq_of_shift_nilpotent _ h (central_nilpotent _ (q).centralDrinfeldUnit_commutes
    (LocallyFinite.finite_length (k := k) X) i e)

/-- Etingof–Gelaki 4.8(1), with the gcd over the entire block. -/
theorem central_order (i : CategoryTheory.Indecomposable X) :
    ∃! r : k, (X.ρ (Z)).HasEigenvalue r ∧ orderOf r ∣ (N)^2 * blockGcd X := by
  have := fiber_nontrivial i.1
  obtain ⟨r,e⟩ := End.exists_eigenvalue (X.ρ (Z))
  refine ⟨r,⟨e,?_⟩,fun _ h => central_unique k H i e h.1⟩
  rw [orderOf_dvd_iff_pow_eq_one,pow_mul,← orderOf_dvd_iff_pow_eq_one,blockGcd,Nat.dvd_setGcd_iff]
  rintro _ ⟨Y,b,s,rfl⟩
  have h := (block_eigenvalue _ (q).centralDrinfeldUnit_commutes b r).mp e
  rw [orderOf_dvd_iff_pow_eq_one,← pow_mul,mul_comm,pow_mul,
    ← single_det (Y.ρ (Z)) r (fun _ => central_unique k H
      (CategoryTheory.indecomposable_of_simple Y) h)]
  exact central_det k H Y.ρ

/-- Etingof–Gelaki 4.8(2). -/
theorem drinfeld_order (i : CategoryTheory.Indecomposable X) {ν : k}
    (e : (X.ρ (U)).HasEigenvalue ν) : orderOf ν ∣ 2 * (N)^2 * blockGcd X := by
  obtain ⟨r,⟨h,d⟩,_⟩ := central_order k H i
  have w := e.pow (2 * (N))
  rw [← map_pow, ← central_power, map_pow] at w
  have eq : ν ^ (2 * (N)) = r ^ (N) := by
    have hz (x : B) : Commute ((Z) ^ (N)) x := ((q).centralDrinfeldUnit_commutes x).pow_left _
    have e₁ := h.pow (N)
    rw [← map_pow] at e₁ w
    exact eq_of_shift_nilpotent _ w (central_nilpotent _ hz
      (LocallyFinite.finite_length (k := k) X) i e₁)
  rw [orderOf_dvd_iff_pow_eq_one, sq, ← mul_assoc, mul_assoc (2 * (N)), pow_mul, eq, ← pow_mul,
    ← mul_assoc, ← sq]
  exact orderOf_dvd_iff_pow_eq_one.mp d

end CatLib.HopfExponent
