/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:00:39 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldPairing
public import CatLib.CategoryTheory.Monoidal.Duality.Retract

/-!
# The descended category is multifusion

Simple representatives have duals by the normalized pairing argument.
Every framed object is a retract of a finite direct sum of these
representatives. Extend the dualities by finite biproducts and idempotent
splittings.
-/

@[expose] public section
noncomputable section
namespace CatLib.AlgebraicTensorCoordinates.DefinedOver
open CategoryTheory MonoidalCategory Semisimple Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [MultifusionCategory k C] {K : IntermediateField ℚ k}
    {P : AlgebraicTensorCoordinates k C} (h : P.DefinedOver K)

/-- Right dual of a simple generator over the field of definition. -/
@[instance_reducible] def rightDual (i : SimpleClass C) :
    letI := h.monoidal
    HasRightDual (Framed.simple K C i) := by
  letI := h.monoidal
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  letI := (simple_duals_of_semisimple k i.rep (ss _) (ss _)).2
  let j := SimpleClass.of (i.repᘁ : C)
  letI : ExactPairing i.rep j.rep := exactPairingCongrRight (SimpleClass.repOfIso (i.repᘁ : C))
  exact { rightDual := Framed.simple K C j, exact := (h.pairing i j).some }

/-- Left dual of a simple generator over the field of definition. -/
@[instance_reducible] def leftDual (i : SimpleClass C) :
    letI := h.monoidal
    HasLeftDual (Framed.simple K C i) := by
  letI := h.monoidal
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  letI := (simple_duals_of_semisimple k i.rep (ss _) (ss _)).1
  let j := SimpleClass.of (ᘁi.rep : C)
  letI : ExactPairing j.rep i.rep := exactPairingCongrLeft (SimpleClass.repOfIso (ᘁi.rep : C))
  exact { leftDual := Framed.simple K C j, exact := (h.pairing j i).some }

/-- Finite sums and retracts of dualizable objects are dualizable. -/
@[instance_reducible] def rigid : letI := h.monoidal
    RigidCategory (Framed K C) := by
  letI := h.monoidal
  letI := h.monoidalPreadditive
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have cover (X : Framed K C) :
      ∃ (n : ℕ) (a : Fin n → SimpleClass C),
        Nonempty (Retract X (⨁ fun i => Framed.simple K C (a i))) := by
    obtain ⟨n,a,p,q,t⟩ := (Framed.generators K C).generate X
    exact ⟨n,a,⟨⟨biproduct.lift p,biproduct.desc q,by rw [biproduct.lift_desc]; exact t⟩⟩⟩
  exact {
    rightDual X := Classical.choice <| by
      obtain ⟨n,a,⟨p⟩⟩ := cover X
      let V (i : Fin n) := Framed.simple K C (a i)
      let (i : Fin n) : HasRightDual (V i) := h.rightDual (a i)
      let := hasRightDualOfBiproduct V (Iso.refl _)
      exact ⟨RetractDuality.rightDual p⟩
    leftDual X := Classical.choice <| by
      obtain ⟨n,a,⟨p⟩⟩ := cover X
      let V (i : Fin n) := Framed.simple K C (a i)
      let (i : Fin n) : HasLeftDual (V i) := h.leftDual (a i)
      let := hasLeftDualOfBiproduct V (Iso.refl _)
      exact ⟨RetractDuality.leftDual p⟩ }

/-- All multifusion axioms hold over the chosen subfield. -/
@[instance_reducible] def multifusion : MultifusionCategory K (Framed K C) := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  letI := h.monoidal
  letI := h.monoidalPreadditive
  letI := h.monoidalLinear
  letI := h.rigid
  letI : IsMultitensorCategory K (Framed K C) := {}
  letI : IsMultifusionCategory K (Framed K C) := {
    semisimple := Framed.semisimple K C }
  exact MultifusionCategory.ofExisting K _

end CatLib.AlgebraicTensorCoordinates.DefinedOver
