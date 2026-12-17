/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:46:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid
public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # Closure under the ribbon trace -/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (r : RibbonStructure C) (X : C)
def closure {n : ℕ} (b : GroupOn n) : End (𝟙_ C) := r.trace ((action X (𝟙_ C) n b).asIso.hom)
theorem closure_conjugate {n : ℕ} (a b : GroupOn n) : closure r X (a*b*a⁻¹) = closure r X b := by
  change r.trace _ = r.trace _
  simp only [map_mul,map_inv, Aut.mul_asIso,Aut.inv_asIso,Iso.trans_hom,Iso.symm_hom]
  exact r.trace_conjugate _ _
end CatLib.ArtinBraid
