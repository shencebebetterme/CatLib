/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:47:48 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.BraidingProjection
public import CatLib.HopfAlgebra.QuantumDouble.DualMap
public import CatLib.HopfAlgebra.FiniteModuleRep.Braided
public import CatLib.HopfAlgebra.Quantum.Factorizability

/-! # The two R-matrix projections on generators of the double

-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory MonoidalCategory FiniteModuleRep Coalgebra
open scoped TensorProduct ModuleCat RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
local notation "L" => regular k H
local notation "D" => reconstructed k H
local notation "U" => fiber k H
open QuasitriangularStructure WithConv
local notation "A" => WithConv (Module.Dual k H)
local notation "B" => H ⊗[k] H
variable (q : QuasitriangularStructure k H)

theorem projection_dual [BraidedCategory (FiniteModuleRep k H)] (φ : A) :
    braidingProjection k H (ofDual k H (dualAntipode k H φ)) =
      firstLeg (k := k) (H := H) ((β_ (L) (L)).hom.hom.hom
        ((1 : H) ⊗ₜ[k] (1 : H))) φ.ofConv := by
  rw [braidingProjection_apply, ofDual_apply, dualOperator, LinearMap.comp_apply,
    dualCopAntipode, LinearEquiv.symm_apply_apply, firstLeg_eq]
  rfl

theorem tensorAction_generator (t : B) :
    (L).tensorAction (L) t ((1 : H) ⊗ₜ[k] (1 : H)) = t := by
  have ev : (L).eval (1 : H) = LinearMap.id (R := k) (M := H) :=
    LinearMap.ext fun h => mul_one h
  rw [tensorAction_apply_tmul, ev, TensorProduct.map_id]
  rfl

/-- Restrict along the positive braiding. -/
def positive : D →ₐc[k] H :=
  letI := FiniteModuleRep.braidedCategory q
  braidingRetraction k H

/-- Restrict along the reverse braiding. -/
def negative : D →ₐc[k] H :=
  letI := FiniteModuleRep.braidedCategory q
  letI := reverseBraiding (C)
  braidingRetraction k H

@[simp] theorem positive_ofAlgebra (x : H) :
    positive k H q (ofAlgebra k H x) = x := by
  let := FiniteModuleRep.braidedCategory q
  exact braidingProjection_ofAlgebra k H x

@[simp] theorem negative_ofAlgebra (x : H) :
    negative k H q (ofAlgebra k H x) = x := by
  let := FiniteModuleRep.braidedCategory q
  let := reverseBraiding (C)
  exact braidingProjection_ofAlgebra k H x

theorem positive_dual (φ : A) :
    positive k H q (ofDual k H (dualAntipode k H φ)) = firstLeg q.flipped.val φ.ofConv := by
  let := FiniteModuleRep.braidedCategory q
  refine (projection_dual k H φ).trans ?_
  change firstLeg (Algebra.TensorProduct.comm k H H
    ((L).tensorAction (L) q.R.val ((1 : H) ⊗ₜ[k] (1 : H)))) φ.ofConv = _
  rw [tensorAction_generator, q.flipped_val]

theorem negative_dual (φ : A) :
    negative k H q (ofDual k H (dualAntipode k H φ)) = firstLeg (q.R⁻¹).val φ.ofConv := by
  let := FiniteModuleRep.braidedCategory q
  let := reverseBraiding (C)
  refine (projection_dual k H φ).trans ?_
  change firstLeg (k := k) (H := H)
    ((L).tensorAction (L) (q.R⁻¹).val ((1 : H) ⊗ₜ[k] (1 : H))) φ.ofConv = _
  rw [tensorAction_generator]

end CatLib.QuantumDouble
