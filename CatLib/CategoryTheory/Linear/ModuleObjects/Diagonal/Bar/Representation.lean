/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:55:58 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Action


/-! # Representing the bar algebra on the total tensor product
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k H C) (n : ℕ)

/-- Act on the right-associated tensor product of a tuple. -/
def onWords : power k H n →ₐ[k] End (evaluated (forget k H C) n) where
  toFun x := End.of {
    app X := (action X x).asHom
    naturality _ _ f := (action_natural f x).symm }
  map_zero' := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_zero (action X))))
  map_one' := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_one (action X))))
  map_mul' a b := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_mul (action X) a b)))
  map_add' a b := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom (map_add (action X) a b)))
  commutes' r := End.ext (NatTrans.ext (funext fun X => congrArg End.asHom ((action X).commutes r)))

/-- Extend from standard words to diagrams of intervals. -/
def representation : power k H n →ₐ[k] Cochains (forget k H C) (Fin (n+1)) :=
  (endAlgEquivOfPrecomp k (tuples (ModuleObjects k H C) n)
    (total (forget k H C) (Fin (n+1)))).symm.toAlgHom.comp (onWords k H C n)

variable {k H C n}

theorem representation_app (x : power k H n) (X : Fin n → ModuleObjects k H C) :
    (representation k H C n x).asHom.app ((tuples _ n).functor.obj X) = (action X x).asHom :=
  NatTrans.congr_app (congrArg End.asHom
    ((endAlgEquivOfPrecomp k (tuples (ModuleObjects k H C) n)
      (total (forget k H C) (Fin (n+1)))).apply_symm_apply (onWords k H C n x))) X

theorem word_ext {s t : Cochains (forget k H C) (Fin (n+1))}
    (h : ∀ X, s.asHom.app ((tuples _ n).functor.obj X) =
      t.asHom.app ((tuples _ n).functor.obj X)) : s = t :=
  (endAlgEquivOfPrecomp k (tuples (ModuleObjects k H C) n)
    (total (forget k H C) (Fin (n+1)))).injective (End.ext (NatTrans.ext (funext h)))

/-- Applying the diagonal on an arbitrary diagram recovers the original
action, without choosing a bracketing for that diagram. -/
theorem representation_diagonal (a : H) (X : Strings (ModuleObjects k H C) n) :
    (representation k H C n (diagonal k H n a)).asHom.app X =
      ((X.edge (bot_le : ⊥ ≤ ⊤)).ρ a).asHom := by
  let t : Cochains (forget k H C) (Fin (n+1)) := End.of {
    app Y := ((Y.edge (bot_le : ⊥ ≤ ⊤)).ρ a).asHom
    naturality _ _ f := (comm (f.app _) a).symm }
  suffices h : representation k H C n (diagonal k H n a) = t by rw [h]
  apply word_ext
  intro Y
  rw [representation_app, action_diagonal]
  rfl

end CatLib.ModuleObjects.Diagonal.Bar
