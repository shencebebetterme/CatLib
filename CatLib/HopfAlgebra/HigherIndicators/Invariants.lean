/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:05:22 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Rotation

/-! # The first formula for higher indicators -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open Words
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k V)
local notation "C" => coeff k π b
local notation "M" => LinearMap.toMatrixAlgEquiv b
attribute [local instance] dualHopfAlgebra

variable [CharZero k] [IsSemisimpleRing H]
local notation "A" => tensorRep k π b
local notation "R" => rotate k ι
local notation "Q" => projection k π b
local notation "W" m => (Fin m → ι) → k
local notation "E" => Matrix.toLinAlgEquiv'

def invariants (m : ℕ) := LinearMap.range ((E) ((Q) m))
local notation "U" => invariants k π b

section
omit [CharZero k]

theorem averaging (m : ℕ) : LinearMap.IsProj ((U) m) ((E) ((Q) m)) := by
  refine ⟨fun x => ⟨x,rfl⟩, ?_⟩
  rintro _ ⟨y,rfl⟩
  exact DFunLike.congr_fun ((map_mul (E) _ _).symm.trans
    (congrArg (E) (projection_sq k π b m))) y

theorem mem_invariants (m : ℕ) (v : W m) :
    v ∈ (U) m ↔ ∀ h : H, (E) ((A) m h) v = (ε) h • v := by
  constructor
  · rintro ⟨w,rfl⟩ h
    change ((E) ((A) m h) * (E) ((A) m (I₀))) w = _
    rw [← map_mul,← map_mul,(show h * (I₀) = _ from integral_mem k H h),
      map_smul,map_smul]
    rfl
  · intro h
    exact ⟨v, by simpa only [projection,integral_norm,one_smul] using h (I₀)⟩

theorem multiplicity (m : ℕ) :
    (finrank k ((U) m) : k) = (character k π ^ m).ofConv (I₀) :=
  (averaging k π b m).trace.symm.trans
    ((Matrix.trace_toLin'_eq _).trans (trace_projection k π b m))

end

theorem stable (m : ℕ) : ∀ v ∈ (U) m, (E) ((R) m) v ∈ (U) m := by
  rintro _ ⟨w,rfl⟩
  exact ⟨(E) ((R) m) w, DFunLike.congr_fun ((rotation_commutes k π b m).map (E)).eq w⟩

def rotation (m : ℕ) : End k ((U) m) := ((E) ((R) m)).restrict (stable k π b m)

theorem rotation_period (m : ℕ) [NeZero m] : rotation k π b m ^ m = 1 := by
  rw [rotation, Module.End.pow_restrict]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change ((E) ((R) m) ^ m) v.val = v.val
  rw [← map_pow, rotate_period,map_one]
  rfl

/-- The character indicator is the trace of the cyclic shift on the
invariant subspace of the tensor power. -/
theorem first (m : ℕ) [NeZero m] :
    LinearMap.trace k ((U) m) (rotation k π b m) = indicator k π m := by
  let f : (W m) →ₗ[k] ((U) m) := ((E) ((Q) m)).rangeRestrict ∘ₗ (E) ((R) m)
  have e : rotation k π b m = f ∘ₗ ((U) m).subtype := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact ((averaging k π b m).map_id _ (stable k π b m _ x.property)).symm
  rw [e,LinearMap.trace_comp_comm']
  change LinearMap.trace k (W m) ((E) ((Q) m) * (E) ((R) m)) = _
  rw [← map_mul]
  refine (Matrix.trace_toLin'_eq _).trans ?_
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact first_projected k π b m

end CatLib.HigherIndicator
