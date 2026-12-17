/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:41:36 +08:00
-/
module

public import CatLib.RepresentationTheory.Chevalley
public import CatLib.LieTheory.CompleteReducibility
public import Mathlib.Algebra.Lie.Prod

/-! # Removing the scalar part of a Lie representation

Subtract the normalized trace. Irreducibility and splitting of characteristic
polynomials survive this operation. On the resulting representation every
solvable ideal acts by traceless scalar matrices and hence by zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepresentationTheory
open LieModule LieAlgebra Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable (k L V : Type*) [Field k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]

/-- The trace divided by the dimension is a linear character. -/
def meanTrace : L →ₗ[k] k :=
  (finrank k V : k)⁻¹ • (LinearMap.trace k V).comp (toEnd k L V).toLinearMap

@[simp] theorem meanTrace_lie (x y : L) : meanTrace k L V ⁅x,y⁆ = 0 := by
  change (finrank k V : k)⁻¹ * LinearMap.trace k V (toEnd k L V ⁅x,y⁆) = 0
  rw [LieHom.map_lie, LinearMap.trace_lie, mul_zero]

/-- The scalar-free part of a Lie representation. -/
def tracelessAction : L →ₗ⁅k⁆ End k V where
  toLinearMap := (toEnd k L V).toLinearMap - (meanTrace k L V).smulRight 1
  map_lie' := by
    intro x y
    change toEnd k L V ⁅x,y⁆ - meanTrace k L V ⁅x,y⁆ • 1 =
      ⁅toEnd k L V x - meanTrace k L V x • 1,toEnd k L V y - meanTrace k L V y • 1⁆
    rw [LieHom.map_lie,meanTrace_lie,zero_smul,sub_zero]
    simp only [sub_lie,lie_sub,lie_smul,smul_lie]
    simp [Ring.lie_def]

theorem tracelessAction_apply (x : L) :
    tracelessAction k L V x = toEnd k L V x - meanTrace k L V x • 1 := rfl

variable [CharZero k] [FiniteDimensional k V]

theorem trace_tracelessAction [Nontrivial V] (x : L) :
    LinearMap.trace k V (tracelessAction k L V x) = 0 := by
  have hn : (finrank k V : k) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [tracelessAction_apply, map_sub, map_smul]
  change LinearMap.trace k V (toEnd k L V x) - ((finrank k V : k)⁻¹ *
    LinearMap.trace k V (toEnd k L V x)) * LinearMap.trace k V LinearMap.id = 0
  rw [LinearMap.trace_id, mul_comm _ (finrank k V : k), ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul, sub_self]

variable (S : Type*) [LieRing S] [LieAlgebra k S] [LieRingModule S V] [LieModule k S V]
    (π : L →ₗ⁅k⁆ S) (surj : Function.Surjective π)
    (h : ∀ x, toEnd k S V (π x) = tracelessAction k L V x)

omit [CharZero k] [FiniteDimensional k V] in
include h in
/-- Subtracting scalars does not change the invariant subspaces. -/
theorem irreducible_of_tracelessAction [IsIrreducible k L V] :
    IsIrreducible k S V := by
  have := nontrivial_of_isIrreducible k L V
  apply LieModule.IsIrreducible.mk
  intro U hu
  let N : LieSubmodule k L V :=
    { toSubmodule := U.toSubmodule
      lie_mem := by
        intro x m hm
        have eq : ⁅π x,m⁆ = ⁅x,m⁆ - meanTrace k L V x • m :=
          LinearMap.congr_fun (h x) m
        rw [← sub_add_cancel ⁅x,m⁆ (meanTrace k L V x • m), ← eq]
        exact U.toSubmodule.add_mem (U.lie_mem hm) (U.toSubmodule.smul_mem _ hm) }
  have : N ≠ ⊥ := fun eq => hu ((LieSubmodule.toSubmodule_inj _ _).mp
    (congrArg (fun t : LieSubmodule k L V => t.toSubmodule) eq))
  have ht := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left this
  exact (LieSubmodule.toSubmodule_inj _ _).mp (congrArg (fun t : LieSubmodule k L V => t.toSubmodule) ht)

omit [CharZero k] [FiniteDimensional k V] in
include h surj in
/-- The generalized eigenspace decomposition is translated by the mean trace. -/
theorem triangularizable_of_tracelessAction [IsTriangularizable k L V] :
    IsTriangularizable k S V := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := surj y
  apply top_unique
  rw [← IsTriangularizable.maxGenEigenspace_eq_top (R := k) (M := V) x]
  apply iSup_le
  intro μ
  apply le_iSup_of_le (μ - meanTrace k L V x)
  intro m hm
  rw [End.mem_maxGenEigenspace] at hm ⊢
  rw [h, tracelessAction_apply, sub_smul, sub_sub_sub_cancel_right]
  exact hm

include h surj in
/-- Any solvable ideal in the joint image acts trivially on this simple summand. -/
theorem solvable_ideal_trivial_of_tracelessAction [IsIrreducible k L V] [IsTriangularizable k L V]
    (I : LieIdeal k S) [IsSolvable I] (a : I) : toEnd k S V a = 0 := by
  have := irreducible_of_tracelessAction k L V S π h
  have := triangularizable_of_tracelessAction k L V S π surj h
  have := nontrivial_of_isIrreducible k L V
  obtain ⟨χ,hχ⟩ := scalar_action_of_solvable_ideal k S V I
  have eq : toEnd k S V a = χ a • LinearMap.id := LinearMap.ext (hχ a)
  have hz : LinearMap.trace k V (toEnd k S V a) = 0 := by
    obtain ⟨x,hx⟩ := surj a
    rw [← hx,h,trace_tracelessAction]
  have hn : (finrank k V : k) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [eq,map_smul,LinearMap.trace_id,smul_eq_mul] at hz
  rw [eq,(mul_eq_zero.mp hz).resolve_right hn,zero_smul]

end CatLib.RepresentationTheory
