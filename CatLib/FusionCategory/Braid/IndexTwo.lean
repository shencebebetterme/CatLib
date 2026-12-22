/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:21:20 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Dichotomy
public import CatLib.FusionCategory.Grading.IndexTwo
public import CatLib.FusionCategory.Witt.IntegralBraided

/-! # Adjoint containment at relative index at most two -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
local notation "e" => fusionUnitClass (C := C) k
local notation "B" => fusionBasedRingData (C := C) k
local notation "P" => ClosedSimpleClasses.invertibles k C

open Finset DegreeTwo
variable [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

/-- A subcategory occupying at least half the dimension of T contains
the adjoint subcategory of T. This argument only needs the two Perron
identities and closure under duality and products. -/
theorem adjoint_le_of_half (le : S ≤ T) (half : T.fpDim ≤ 2 * S.fpDim) :
    T.adjoint ≤ S := by
  apply (property_le_iff ..).mp
  rw [property_adjoint]
  exact adjointSubcategory_le_of_half le half

/-- A symmetric subcategory of dimension at least √(dim C / 2)
suffices in the integral nondegenerate case. -/
theorem groupTheoretical_of_large_symmetric [CharZero k] (nd : IsMugerNondegenerate C)
    (int : IsIntegralFusion (C := C) k) (sym : S ≤ S.centralizer)
    (size : fusionGlobalFPDim (C := C) k ≤ 2 * S.fpDim ^ 2) :
    IsGroupTheoreticalFusion k C := by
  apply groupTheoretical_of_adjoint_centralizer_le S sym _ int
  apply adjoint_le_of_half sym
  apply le_of_mul_le_mul_left _ S.fpDim_pos
  rw [S.fpDim_mul_centralizer_of_ambient_nondegenerate nd]
  exact size.trans_eq (by ring)

end CatLib.ClosedSimpleClasses
