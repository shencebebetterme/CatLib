/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:36:28 +08:00
-/
module

public import CatLib.FusionCategory.Witt.DiagonalCriterion
public import CatLib.FusionCategory.Witt.IntegralLagrangian
public import CatLib.FusionCategory.Grading.MaximalSymmetricGrading

/-! # Group-theoretical integral braided categories (EGNO 9.14.14–15) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C] [BraidedFusionCategory k C]
local instance centerIntegralBraided : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- EGNO 9.14.14. For a symmetric K with (K′)ad inside K, use the two
lifts of K″ and the diagonal simple objects of K′. -/
theorem groupTheoretical_of_adjoint_centralizer_le (K : ClosedSimpleClasses k C)
    (sym : K ≤ K.centralizer) (adj : K.centralizer.adjoint ≤ K)
    (integral : IsIntegralFusion (C := C) k) : IsGroupTheoreticalFusion k C := by
  let := SimpleClass.fintype k C
  have h := ClosedSimpleClasses.centralizer_antitone sym
  exact groupTheoretical_of_selfCentralizing_subcategory k _
    (diagonal_selfCentralizing K.centralizer h (adj.trans K.le_centralizer_centralizer)) integral

/-- EGNO 9.14.15. Every integral nilpotent braided fusion category is
group-theoretical. -/
theorem groupTheoretical_of_integral_nilpotent_braided
    (integral : IsIntegralFusion (C := C) k) (nil : IsNilpotentFusion C) :
    IsGroupTheoreticalFusion k C := by
  let := SimpleClass.fintype k C
  obtain ⟨K, maxK, adj⟩ := ClosedSimpleClasses.exists_symmetric_centralizer_adjoint (k := k) nil
  exact groupTheoretical_of_adjoint_centralizer_le K maxK.1 adj integral

end CatLib
