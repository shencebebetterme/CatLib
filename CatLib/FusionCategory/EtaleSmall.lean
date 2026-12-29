/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:03:39 +08:00
-/
module

public import CatLib.FusionCategory.CondensableVacuum

/-! # Condensation below Frobenius–Perron dimension eight

In a nondegenerate braided fusion category of dimension less than eight,
every proper connected étale algebra is Lagrangian. Indeed, the rank
of its category of local modules is strictly less than two.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C]

theorem IsConnectedEtaleAlgebraObject.lagrangian_of_lt_eight {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)
    (small : fusionGlobalFPDim (C := C) k < 8)
    (proper : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) : IsLagrangianAlgebra k A := by
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  let := SimpleClass.fintype k (LocalModules A)
  have d := LocalModules.four_mul_globalFPDim_le k A ha nd proper
  have r := rank_le_globalFPDim (C := LocalModules A) k
  have rank : Fintype.card (SimpleClass (LocalModules A)) < 2 := by
    exact_mod_cast (by linarith : (Fintype.card (SimpleClass (LocalModules A)) : ℝ) < 2)
  have sub := Fintype.card_le_one_iff_subsingleton.mp (Nat.le_of_lt_succ rank)
  exact (isLagrangianAlgebra_iff_local_dimension_one k A ha nd).mpr
    ((fusionGlobalFPDim_eq_one_iff_unitClass k).mpr fun _ => sub.elim _ _)

end CatLib
