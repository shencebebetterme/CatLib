/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:55:41 +08:00
-/
module

public import CatLib.FusionCategory.MugerRule
public import CatLib.FusionCategory.Witt.Presentation
public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling

/-! # Multiplication tables of Witt product witnesses

Apply the Müger product rule to the two essential images. This avoids
choosing a particular Deligne model or repeating a multiplicity calculation.
-/

@[expose] public section
namespace CatLib.Witt.Product
open CategoryTheory FusionImage FusionTable
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}
    (p : Product X Y Z)
include p

theorem relabels_product : Relabels (categoryRule k Z.C)
    (product (categoryRule k X.C) (categoryRule k Y.C)) := by
  let := SimpleClass.fintype k Z.C
  let S := classes k p.F p.ff
  have h : S.centralizer = classes k p.G p.gg := centralizer_eq k p.F p.ff p.G p.gg p.centralizer
  have a := S.relabels_product (nondegenerate_image k p.F p.ff X.nd)
  rw [h] at a
  exact a.trans (((FusionRulesEquiv.nonempty_iff_relabels.mp
    ⟨FusionRulesEquiv.ofImage k p.F p.ff⟩).product
    (FusionRulesEquiv.nonempty_iff_relabels.mp ⟨FusionRulesEquiv.ofImage k p.G p.gg⟩)).symm)

theorem relabels {I J : Type*} {u : I → I → I → ℕ} {v : J → J → J → ℕ}
    (a : Relabels (categoryRule k X.C) u) (b : Relabels (categoryRule k Y.C) v) :
    Relabels (categoryRule k Z.C) (product u v) :=
  p.relabels_product.trans (a.product b)

end CatLib.Witt.Product
