/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:36:06 +08:00
-/
import CatLib.HopfAlgebra.YetterDrinfeld.Reconstruct

open CatLib CatLib.YetterDrinfeld CategoryTheory MonoidalCategory FiniteRightComodule
open scoped TensorProduct ModuleCat

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]
  (Z W : Center (FiniteRightComodule k H))

#check CatLib.YetterDrinfeld.exists_coefficient
#check linearAction
#check gamma_linearAction
#check linearAction_unique
#check gamma_tensor
#check action
#check action_contract
#check action_unique
#check action_comm
#check comm_of_action
#check existsUnique_centerHom

example (X : FiniteRightComodule k H) (x : X.obj) (z : Z.1.obj) :
    gamma k H Z X (x ⊗ₜ[k] z) =
      actionTensor k H (action k H Z).toLinearMap z (X.coaction.coact x) :=
  gamma_apply k H Z X x z

example (f : Z.1 ⟶ W.1)
    (h : ∀ (a : H) (z : Z.1.obj), linear f (action k H Z a z) = action k H W a (linear f z)) :
    ∃! g : Z ⟶ W, g.f = f :=
  existsUnique_centerHom k H f h

#print axioms CatLib.YetterDrinfeld.exists_coefficient
#print axioms CatLib.YetterDrinfeld.linearAction_unique
#print axioms CatLib.YetterDrinfeld.gamma_tensor
#print axioms CatLib.YetterDrinfeld.action
#print axioms CatLib.YetterDrinfeld.gamma_apply
#print axioms CatLib.YetterDrinfeld.action_unique
#print axioms CatLib.YetterDrinfeld.action_comm
#print axioms CatLib.YetterDrinfeld.existsUnique_centerHom
