/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:33:09 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.CoreForm
public import CatLib.FusionCategory.NearGroup.ReducedBlocks
public import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Near groups with one copy of each Weyl character

For multiplicity equal to the group order the blocks are one dimensional.
We retain only the coefficients unaffected by a common change of scale on
the multiplicity basis. Compare Izumi, *A Cuntz algebra approach to the
classification of near-group categories*, §9. No adjoint or positivity
hypothesis is used here.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Scalar coefficients independent of the common scaling of a Weyl basis. -/
structure Scalars (G : Type) where
  pair : G → G → ℂ
  phase : G → ℂ
  turn : ℂ
  vacuum : ℂ
  core : G → ℂ

variable {I M G D : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Unique D] {N : Rules I M} (S : NearGroup N G)
  (R : N.Recoupling ℂ) (coord : G × D ≃ M)

/-- Remove the singleton coordinate from the character basis. -/
def singleLabel : G ≃ M := (Equiv.prodUnique G D).symm.trans coord

omit [Fintype M] [DecidableEq M] [AddCommGroup G] in
theorem singleLabel_apply (i : G) : singleLabel coord i = coord (i,default) := rfl

/-- Coefficients used to compare two such recouplings. -/
def scalars : Scalars G where
  pair := S.gXg R
  phase a := S.phaseAction R coord a default default
  turn := S.baseRotation R coord default default
  vacuum := S.cross R 0 0
  core a := S.reducedCore R coord a default default default default

/-- The cap and cup depend on the choice of scale. -/
def capValue := S.pairingForm R coord default default
def cupValue := S.cupForm R coord default default

set_option quotPrecheck false
local notation "β" => S.gXg R
local notation "A" => (S.scalars R coord).phase
local notation "j₀" => (S.scalars R coord).turn
local notation "w₀" => S.capValue R coord
local notation "v₀" => S.cupValue R coord
local notation "t₀" => S.cross R 0 0

variable {S R coord} (h : S.WeylForm R coord)

theorem scalar_zero : A 0 = 1 := by simp [scalars,phaseAction_zero]

include h

variable [Fintype G]

theorem WeylForm.scalar_add (a b : G) :
    A (a+b) = β a b * (A a * A b) := by
  simp [scalars,h.right_addition,h.symmetric b a,Matrix.mul_apply]

theorem WeylForm.scalar_ne (a : G) : A a ≠ 0 :=
  ((h.phaseAction_unit a).map (Matrix.uniqueRingEquiv : Matrix D D ℂ ≃+* ℂ)).ne_zero

variable (vac : S.cross R 0 0 ≠ 0)
include vac

theorem WeylForm.scalar_product : w₀ * v₀ * j₀ = t₀ / Fintype.card G := by
  simpa [capValue,cupValue,scalars,Matrix.mul_apply] using
    congrArg (fun H => H default default) (h.reduced_product vac)

theorem WeylForm.scalar_units : j₀ ≠ 0 ∧ w₀ ≠ 0 ∧ v₀ ≠ 0 := by
  obtain ⟨a,b,c⟩ := h.reduced_units vac
  let f : Matrix D D ℂ ≃+* ℂ := Matrix.uniqueRingEquiv
  exact ⟨(a.map f).ne_zero,(b.map f).ne_zero,(c.map f).ne_zero⟩

theorem WeylForm.scalar_neg (a : G) : A (-a) = A a := by
  apply mul_right_cancel₀ (h.scalar_units vac).2.1
  rw [mul_comm (A (-a))]
  simpa [capValue,scalars,Matrix.mul_apply] using
    congrArg (fun H => H default default) (h.phaseAction_pairing vac a).symm

theorem WeylForm.scalar_square (a : G) : A a ^ 2 = β a a := by
  have eq := h.scalar_add a (-a)
  rw [add_neg_cancel,scalar_zero,h.scalar_neg vac,← pow_two] at eq
  apply mul_left_cancel₀ (S.gXg_ne R a (-a))
  rw [← eq,← h.gXg_add',neg_add_cancel,S.gXg_zero']

/-- A nonsingular pairing of a one-dimensional space has positive sign. -/
theorem WeylForm.scalar_sign {ε : ℂ} (sign : ε ^ 2 = 1)
    (mass : (Fintype.card G : ℂ) * t₀ ^ 2 + ε * (Fintype.card M : ℂ) * t₀ = 1) :
    ε = 1 := by
  apply mul_right_cancel₀ (h.scalar_units vac).2.1
  rw [one_mul]
  exact congrArg (fun H => H default default) (h.pairing_transpose vac sign mass).symm

end CatLib.FusionMultiplicity.NearGroup
