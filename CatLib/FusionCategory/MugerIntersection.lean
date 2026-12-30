/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:11:38 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.MugerDecomposition

/-! # Nondegeneracy of fusion subcategories (EGNO §§8.20–8.21) -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace CatLib.ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
local notation "Sub" => ClosedSimpleClasses k C

omit [Fintype (SimpleClass C)] in
/-- EGNO 8.21.1(ii). Containing all transparent simples removes the extra
summand in the general double centralizer formula. -/
theorem doubleCentralizer_of_contains_center (h : (⊤ : Sub).centralizer ≤ S) :
    S.centralizer.centralizer = S :=
  S.doubleCentralizer.trans (sup_eq_left.mpr h)

/-- EGNO 8.21.4(ii) holds over any algebraically closed field. -/
theorem nondegenerate_centralizer_iff (nd : IsMugerNondegenerate S.Category) :
    IsMugerNondegenerate S.centralizer.Category ↔ IsMugerNondegenerate C := by
  rw [nondegenerate_iff_inf_centralizer, S.centralizer_inf_doubleCentralizer nd,
    isMugerNondegenerate_iff_centralizer_top k]

end CatLib.ClosedSimpleClasses
