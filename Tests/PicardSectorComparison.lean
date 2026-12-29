/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:28:32 +08:00
-/
import CatLib.FusionCategory.Grading.PicardSectorComparison

open CategoryTheory MonoidalCategory CatLib CatLib.PicardModule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) {M N X : PicardModule k C}

example (v : M.product N ⟶ X) :
    sectorHom nd (trianglePairing nd v) = v := by simp

example (t u : Pairing M N X) :
    sectorHom nd t = sectorHom nd u ↔ t.val.IsEquivalent u.val := by
  refine Iff.trans ?_ (t.property.toHom_eq_iff u.property)
  rw [← cancel_epi (relativePairing nd M N).property.toHom,
    relativePairing_sectorHom, relativePairing_sectorHom]

#print axioms CatLib.PicardModule.existsUnique_sectorHom
#print axioms CatLib.PicardModule.nonempty_cell_iff_sectorHom
#print axioms CatLib.PicardModule.isProductMap_iff_sectorHom
