/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:06:28 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Actions
public import CatLib.FusionCategory.Dimension.SquaredNorm.InvolutionTrace
public import Mathlib.Analysis.Complex.Basic

/-! # The trace of the average of the left translations -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix

/-- Sum the traces of a representation. Its total is the group order
times the rank of the projector onto the invariants. -/
theorem representation_trace [Fintype G] (A : G → Matrix M M ℂ)
    (add : ∀ a b, A (a+b) = A a * A b) :
    ∃ r : ℕ, (∑ a, (A a).trace) = Fintype.card G * (r : ℂ) := by
  let d := (Fintype.card G : ℂ)
  have pos : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let U := ∑ a, A a
  have h : U * U = d • U := by
    have eq (g : G) : A g * U = U := by
      rw [show U = ∑ a, A a from rfl,Finset.mul_sum]
      simp_rw [← add]
      exact Equiv.sum_comp (Equiv.addLeft g) A
    change (∑ a, A a) * U = _
    rw [Finset.sum_mul,Finset.sum_congr rfl (fun a _ => eq a),
      Finset.sum_const,Finset.card_univ]
    ext i j
    simp [d]
  have id : IsIdempotentElem (d⁻¹ • U) := by
    unfold IsIdempotentElem
    rw [Matrix.smul_mul,Matrix.mul_smul,h,smul_smul d⁻¹ d,inv_mul_cancel₀ pos,one_smul]
  obtain ⟨r,hr⟩ := SquaredNorm.exists_nat_trace_of_isIdempotentElem _ id
  refine ⟨r,?_⟩
  rw [← hr,trace_smul,smul_eq_mul,← mul_assoc,show (Fintype.card G : ℂ) = d from rfl,
    mul_inv_cancel₀ pos,one_mul,show U = _ from rfl,trace_sum]


end CatLib.FusionMultiplicity.NearGroup
