/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:28:49 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Generators
public import CatLib.CategoryTheory.Monoidal.TensorNerve.PowerAlgebra


/-! # The centre of the tensor algebra represents all operations on bimodules

Davydov, Proposition 6, degreewise comparison. We compute the inverse
at the tuple of outer regular bimodules and use the relations in the
balanced word to prove its centrality.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}

theorem value_central (t : Operators k R n) : value t ∈ centre k R n := by
  apply (central_iff _).mpr
  intro i a
  apply (carrier k R n).injective
  rw [carrier_act, carrier_act, map_mul, map_mul,
    Module.End.mul_apply, Module.End.mul_apply]
  cases i using Fin.cases with
  | zero => rw [π_first, ← value_spec, ← recover t, π_first, map_left]
  | succ i =>
    rw [← π_balanced _ i, rightAt_act, ← recover t, ← recover t, π_balanced _ i]

theorem onWords_value (t : Operators k R n) :
    onWords k R n ⟨value t, value_central t⟩ = t := by
  apply End.ext
  apply NatTrans.ext
  funext X
  refine word_ext fun s => ?_
  rw [onWords_apply, recover]

variable (k R n)

/-- The centre acts faithfully, and every natural operation occurs. -/
def tupleEquiv : centre k R n ≃ₐ[k] Operators k R n where
  __ := onWords k R n
  invFun t := ⟨value t, value_central t⟩
  left_inv z := Subtype.ext (value_onWords z)
  right_inv := onWords_value

local notation "F" => 𝟭 (Modules k R)

/-- The endomorphisms on arbitrary coherent diagrams of intervals. -/
def diagramEquiv : centre k R n ≃ₐ[k] TensorNerve.Cochains (F) (Fin (n+1)) :=
  (tupleEquiv k R n).trans (endAlgEquivOfPrecomp k (TensorNerve.tuples (Modules k R) n)
    (TensorNerve.total (F) (Fin (n+1)))).symm

/-- The degree n isomorphism for ordinary left-associated tensor powers. -/
def powerEquiv : centre k R n ≃ₐ[k] End (TensorNerve.power (F) n) :=
  (diagramEquiv k R n).trans (TensorNerve.endPower (F) n k)

variable {k R n}

theorem diagramEquiv_app (z : centre k R n) (X : Fin n → Modules k R) :
    (diagramEquiv k R n z).asHom.app ((TensorNerve.tuples _ n).functor.obj X) = action X z :=
  NatTrans.congr_app (congrArg End.asHom ((endAlgEquivOfPrecomp k
    (TensorNerve.tuples (Modules k R) n) (TensorNerve.total (F) (Fin (n+1)))).apply_symm_apply
      (tupleEquiv k R n z))) X

theorem diagramEquiv_symm (t : TensorNerve.Cochains (F) (Fin (n+1))) :
    ((diagramEquiv k R n).symm t).val =
      (carrier k R n).symm (underlying (t.asHom.app
        ((TensorNerve.tuples _ n).functor.obj (sample k R n))) (carrier k R n 1)) := rfl

theorem powerEquiv_app (z : centre k R n) (X : Fin n → Modules k R) :
    (powerEquiv k R n z).asHom.app X = (TensorNerve.powerIso (F) n).hom.app X ≫
      action X z ≫ (TensorNerve.powerIso (F) n).inv.app X := by
  exact (TensorNerve.endPower_app (F) n k (diagramEquiv k R n z) X).trans
    (by rw [diagramEquiv_app])

end CatLib.BimodulePowers
