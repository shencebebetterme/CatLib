/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:24:21 +08:00
-/
module

public import CatLib.FusionCategory.Morita.InvertibleClasses
public import CatLib.TensorCategory.Module.BimoduleRestriction

/-!
# Base change of fusion bimodules

Restrict both actions and the balancing along one tensor equivalence.
Neither the product functor nor any component of the reassociation changes.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory Limits
open RestrictAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v w s t
variable {k : Type u} [Field k] {A B : Type*} [Category* A] [Category* B]
    [FusionCategory k A] [FusionCategory k B] (e : A ⥤ B)
    [e.Monoidal] [e.IsEquivalence] [e.Linear k]

/-- Both new actions are restrictions along the same tensor equivalence. -/
def rebase (M : FiniteSemisimpleBimoduleCategory.{v,w} k B B) :
    FiniteSemisimpleBimoduleCategory.{v,w} k A A where
  carrier := M.carrier
  semisimple := M.semisimple
  leftAction := action e M.carrier
  rightAction := right e M.carrier
  bimodule := RestrictAction.bimoduleBoth e M.carrier
  leftAt m := rightExactLinear_comp k M.carrier (F := e)
    ⟨inferInstanceAs (PreservesFiniteColimits e),inferInstance⟩ (M.leftAt m)
  rightAt m := rightExactLinear_comp k M.carrier (F := e)
    ⟨inferInstanceAs (PreservesFiniteColimits e),inferInstance⟩ (M.rightAt m)
  leftBy X := M.leftBy (e.obj X)
  rightBy X := M.rightBy (e.obj X)

variable {M N Q L R P : FiniteSemisimpleBimoduleCategory.{v,w} k B B}
/-- A universal pairing is still universal for the new bimodules. -/
def rebaseProduct (U : BimoduleTensorProduct.{s,t} k B B B M.carrier N.carrier L.carrier) :
    BimoduleTensorProduct.{s,t} k A A A
      (rebase e M).carrier (rebase e N).carrier (rebase e L).carrier where
  toRelativeDeligneTensorProduct := relativeProduct e (M := M.carrier) (N := N.carrier) (P := L.carrier)
    U.toRelativeDeligneTensorProduct
  outer := outer e (M := M.carrier) (N := N.carrier) (P := L.carrier) U.outer

/-- Compatibility with the two outer actions and both inner balancings is preserved. -/
theorem rebase_reassociation (U : BimoduleTensorProduct.{s,t} k B B B M.carrier N.carrier L.carrier)
    (V : BimoduleTensorProduct.{s,t} k B B B L.carrier Q.carrier P.carrier)
    (W : BimoduleTensorProduct.{s,t} k B B B N.carrier Q.carrier R.carrier)
    (S : BimoduleTensorProduct.{s,t} k B B B M.carrier R.carrier P.carrier)
    {a : U.tensor.obj.tripleLeft V.tensor.obj ≅ W.tensor.obj.tripleRight S.tensor.obj}
    (h : BalancedBifunctor.IsReassociation U.outer V.outer W.outer S.outer a) :
    BalancedBifunctor.IsReassociation (rebaseProduct e U).outer (rebaseProduct e V).outer
      (rebaseProduct e W).outer (rebaseProduct e S).outer a where
  left X := h.left (e.obj X)
  right X := h.right (e.obj X)
  balance₁ X := h.balance₁ (e.obj X)
  balance₂ X m n p := by
    have t : (rebaseProduct e U).outer.rightIso m n X = U.outer.rightIso m n (e.obj X) :=
      Iso.ext rfl
    rw [t]
    exact h.balance₂ (e.obj X) m n p

end CatLib.FiniteSemisimpleBimoduleCategory
