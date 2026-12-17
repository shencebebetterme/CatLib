/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:21:58 +08:00
-/
import CatLib.FusionCategory.Witt.CancelCenter

/-! # Recovering a braided product factor via local modules -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory CatLib.Witt
open scoped CategoryTheory.Obj
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y Z : Model k} (p : Product X Y Z) (L : Mon Y.C) (lag : IsLagrangianAlgebra k L.X)

example :
    letI := LocalModules.braidedFusion k (p.G.obj L.X) (lag.1.map p.G p.gg)
    LinearBraidedEquivalence k X.C (LocalModules (p.G.obj L.X)) :=
  p.localEquivalence L lag

example (V : X.C) :
    letI := LocalModules.braidedFusion k (p.G.obj L.X) (lag.1.map p.G p.gg)
    ((p.localEquivalence L lag).equiv.functor.obj V).obj.A = p.F.obj V ⊗ p.G.obj L.X := rfl

include p in
example (hy : IsCenter Y) (hz : IsCenter Z) : IsCenter X :=
  (isCenter_iff_hasLagrangian X).mpr (p.cancel_center hy.hasLagrangian hz.hasLagrangian)

#print axioms CatLib.LocalModules.freeOnBraided
#print axioms CatLib.LocalModules.freeOn_hom_finrank
#print axioms CatLib.LocalModules.freeOnFullyFaithful
#print axioms CatLib.Witt.Product.localEquivalence
#print axioms CatLib.Witt.Product.cancel_center
