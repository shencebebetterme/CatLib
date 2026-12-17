/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:47:17 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.DualTriangles
public import CatLib.HopfAlgebra.QuasiRep.RingCategory
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Duality on quasi-bialgebra modules (EGNO §5.13, p. 113)

A quasi-antipode supplies left duals in EGNO's convention. If the
antipode is bijective, every representation is the dual of the one
obtained using its inverse, which gives the opposite pairing as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiAntipode

open CategoryTheory MonoidalCategory QuasiBialgebra
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
  {Q : QuasiBialgebra k H} (s : QuasiAntipode Q) (X : FiniteModuleRep k H)

set_option backward.isDefEq.respectTransparency false

local notation "S₀" => unopAntipode s.S

/-- Equation (5.27) supplies the intertwiners and (5.28) the two triangles. -/
@[instance_reducible] def exactPairing :
    letI := Q.monoidalCategory
    ExactPairing X (s.dual X) := by
  letI := Q.monoidalCategory
  exact {
    coevaluation' := s.dualCoevaluation X
    evaluation' := s.dualEvaluation X
    coevaluation_evaluation' := s.coevaluation_evaluation X
    evaluation_coevaluation' := s.evaluation_coevaluation X }

/-- EGNO left duals, called right duals in Mathlib. No inverse of S is required. -/
@[instance_reducible] def rightRigidCategory :
    letI := Q.monoidalCategory
    RightRigidCategory (FiniteModuleRep k H) := by
  letI := Q.monoidalCategory
  exact { rightDual Y := { rightDual := s.dual Y, exact := s.exactPairing Y } }

variable (hS : Function.Bijective s.S)

/-- The underlying inverse of a bijective quasi-antipode. -/
def inverse : H ≃ₗ[k] H :=
  (LinearEquiv.ofBijective S₀ ((MulOpposite.opLinearEquiv k).symm.bijective.comp hS)).symm

@[simp] theorem inverse_unop (a : H) : s.inverse hS (S₀ a) = a :=
  (s.inverse hS).apply_symm_apply a

@[simp] theorem unop_inverse (a : H) : S₀ (s.inverse hS a) = a :=
  (s.inverse hS).symm_apply_apply a

@[simp] theorem inverse_one : s.inverse hS 1 = 1 := by
  simpa only [s.unop_one] using s.inverse_unop hS 1

theorem inverse_mul (a b : H) : s.inverse hS (a * b) = s.inverse hS b * s.inverse hS a := by
  apply (s.inverse hS).symm.injective
  change S₀ (s.inverse hS (a * b)) = S₀ (s.inverse hS b * s.inverse hS a)
  rw [s.unop_inverse, s.unop_mul, s.unop_inverse, s.unop_inverse]

/-- The contragredient representation obtained using the inverse antipode. -/
def inverseDual : FiniteModuleRep k H :=
  X.dualOf (s.inverse hS).toLinearMap (s.inverse_one hS) (s.inverse_mul hS)

/-- The ordinary bidual isomorphism intertwines these opposite dual actions. -/
def bidualIso : X ≅ s.dual (s.inverseDual X hS) :=
  FiniteModuleRep.isoMk (Module.evalEquiv k X.V).toModuleIso (fun a x => by
    apply LinearMap.ext
    intro φ
    change (show Module.Dual k X.V from φ) (X.ρ a x) =
      (show Module.Dual k X.V from φ) (X.ρ (s.inverse hS (S₀ a)) x)
    rw [s.inverse_unop])

/-- The opposite pairing is obtained by transporting the first pairing through the bidual. -/
@[instance_reducible] def inverseExactPairing :
    letI := Q.monoidalCategory
    ExactPairing (s.inverseDual X hS) X := by
  letI := Q.monoidalCategory
  letI := s.exactPairing (s.inverseDual X hS)
  exact exactPairingCongrRight (s.bidualIso X hS)

/-- Modules over a quasi-Hopf algebra are rigid, including for infinite-dimensional algebras. -/
@[instance_reducible] def rigidCategory :
    letI := Q.monoidalCategory
    RigidCategory (FiniteModuleRep k H) := by
  letI := Q.monoidalCategory
  exact {
    toRightRigidCategory := s.rightRigidCategory
    leftDual Y := { leftDual := s.inverseDual Y hS, exact := s.inverseExactPairing Y hS } }

/-- EGNO p. 113. The finite-dimensional modules of a quasi-Hopf algebra form a tensor category. -/
theorem isTensorCategory :
    letI := Q.monoidalCategory
    letI := Q.monoidalPreadditive
    letI := s.rigidCategory hS
    IsTensorCategory k (FiniteModuleRep k H) := by
  let := Q.monoidalCategory
  let := Q.monoidalPreadditive
  let := s.rigidCategory hS
  let := Q.ringCategory
  exact { unit_scalars := Q.unit_scalars }

end CatLib.QuasiAntipode
