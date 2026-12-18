/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:12:55 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Determinant.Canonical
public import CatLib.HopfAlgebra.Exponent.Monodromy

/-! # The determinant of the Drinfeld element on every representation of the double -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Det
open Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

open WithConv QuantumDouble
open scoped RingTheory.LinearMap
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (π : reconstructed k H →ₐ[k] End k V)
local notation "L" => Algebra.lmul k (B)
local notation "R₀" => Units.val (universalR k H)
local notation "N" => finrank k H

theorem left_regular : LinearMap.det (pair (L) π (R₀)) = 1 := by
  let τ := π.comp (ofDual k H)
  have : FiniteDimensional k (D) := Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
  have d : finrank k (D) = (N) := (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq.trans
    (Subspace.dual_finrank_eq ..)
  change LinearMap.det (pair (L) π
    (Algebra.TensorProduct.map (ofAlgebra k H) (ofDual k H) (T))) = _
  rw [pair_map]
  have e (a x : H) (p : D) :
      orderedEquiv k H (Algebra.lmul k H a x ⊗ₜ[k] p) =
        ((L).comp (ofAlgebra k H)) a (orderedEquiv k H (x ⊗ₜ[k] p)) := by
    simp [mul_assoc]
  rw [repeated (Algebra.lmul k H) τ _ (orderedEquiv k H) e, d, canonical_det]

theorem right_regular : LinearMap.det (pair π (L) (R₀)) = 1 := by
  let τ := π.comp (ofAlgebra k H)
  have : FiniteDimensional k (D) := Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
  change LinearMap.det (pair π (L)
    (Algebra.TensorProduct.map (ofAlgebra k H) (ofDual k H) (T))) = _
  rw [pair_map]
  have e (a x : D) (p : H) :
      reverseOrderedEquiv k H (Algebra.lmul k (D) a x ⊗ₜ[k] p) =
        ((L).comp (ofDual k H)) a (reverseOrderedEquiv k H (x ⊗ₜ[k] p)) := by
    simp [mul_assoc]
  rw [repeated_right τ (Algebra.lmul k (D)) _ (reverseOrderedEquiv k H) e, canonical_det]

theorem monodromy_regular : LinearMap.det (pair (L) π (monodromy k H)) = 1 := by
  change LinearMap.det (pair (L) π
    (Algebra.TensorProduct.comm k (B) (B) (R₀) * (R₀))) = _
  rw [map_mul, map_mul, flip, left_regular, right_regular, one_mul]

/-- Etingof–Gelaki Lemma 4.7(2). No semisimplicity or splitting hypothesis. -/
theorem drinfeld_det : LinearMap.det (π (U)) ^ ((N)^2) = 1 := by
  have e := congrArg (fun z => LinearMap.det (pair (L) π z)) (drinfeld_delta k H)
  rw [map_mul, map_mul, monodromy_regular, mul_one, pair_tmul, tensor, finrank_reconstructed] at e
  have d : LinearMap.det (diagonal π (U)) =
      LinearMap.det ((L) (U)) ^ finrank k V * LinearMap.det (π (U)) ^ ((N)^2) := e
  rw [det_diagonal] at d
  have nz : LinearMap.det ((L) (U)) ≠ 0 :=
    (((q).drinfeldUnit.isUnit.map (L)).map LinearMap.det).ne_zero
  exact mul_left_cancel₀ (pow_ne_zero _ nz) (d.symm.trans (mul_one _).symm)

end CatLib.HopfExponent.Det
