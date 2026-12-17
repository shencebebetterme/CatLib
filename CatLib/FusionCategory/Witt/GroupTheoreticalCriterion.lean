/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:51:48 +08:00
-/
module

public import CatLib.FusionCategory.Witt.CenterProjection
public import CatLib.FusionCategory.Dimension.MoritaIntegrality

/-! # Recognizing nondegenerate group-theoretical fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] {C : Type v} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- DGNO, Corollary 4.14. No ribbon structure is needed. -/
theorem groupTheoretical_iff_integral_symmetric (nd : IsMugerNondegenerate C) :
    IsGroupTheoreticalFusion k C ↔ IsIntegralFusion (C := C) k ∧
      ∃ K : ClosedSimpleClasses k C, K ≤ K.centralizer ∧ K.centralizer.adjoint ≤ K := by
  refine ⟨fun h => ?_,fun ⟨integral,K,sym,adj⟩ =>
    groupTheoretical_of_adjoint_centralizer_le K sym adj integral⟩
  let := SimpleClass.fintype k (Center C)
  have integral := h.integral
  obtain ⟨S,self⟩ := (groupTheoretical_iff_selfCentralizing k integral).mp h
  exact ⟨integral,_,symmetric_slice k nd S self⟩

end CatLib
