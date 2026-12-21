/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:31:22 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.ProductEquivalence
public import CatLib.TensorCategory.HopfAlgebroid.Finite

/-! # Reconstruction over the algebra of functions on the simple classes -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

variable {k I : Type u} [Field k] [Fintype I] {C : Type*} [Category.{u} C]
    [FusionCategory k C] (e : I ≃ SimpleClass C) (s : IsSplit k C)

include e s in
/-- Corollary 9.5 over an arbitrary field, with the specified split base. -/
theorem split_base : HopfAlgebroid.Realization k C (FiniteBimodule k (I → k)) := by
  classical
  let g := SimpleClass.gradedEquivalence e s (IsMultifusionCategory.semisimple (k := k))
  let : g.functor.Linear k := inferInstanceAs ((SimpleClass.multiplicities (k := k) e).Linear k)
  let E := g.trans (GradedVec.productEquivalence k I)
  let : E.functor.Linear k := inferInstanceAs
    ((g.functor ⋙ (GradedVec.productEquivalence k I).functor).Linear k)
  exact HopfAlgebroid.over_presentation k C (I → k) E

end CatLib.Bimonad.Fibre
