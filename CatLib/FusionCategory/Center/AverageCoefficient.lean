/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:23:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionExtension
public import CatLib.FusionCategory.Finiteness.GrothendieckMaps

/-! # Coefficients of the restricted induced unit as traces of fusion matrices -/

public section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

theorem averageUnit_coefficient (i : SimpleClass C) :
    (simpleBasis ℂ).repr (averageUnit (C:=C)) i =
      ∑ j : SimpleClass C, (simpleBasis ℂ).repr (of i.rep * of j.rep) j := by
  rw [averageUnit_eq_sum,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← of_tensor,← of_tensor,repr_of,repr_of,
    ← (tensorRightHomLinearEquiv ℂ i.rep j.rep (j.repᘁ : C) j.rep).finrank_eq,
    simple_hom_finrank_swap ℂ j.rep (i.rep ⊗ j.rep)]

end CatLib.FusionCenter.Restriction
