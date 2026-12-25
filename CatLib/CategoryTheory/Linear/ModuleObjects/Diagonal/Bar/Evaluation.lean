/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:58:09 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Generator


/-! # Evaluation on regular modules recovers the whole bar algebra

This proof works over any commutative ground ring. Generation uses maps
from the regular modules and tensor product induction.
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
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)

variable {n : ℕ}

abbrev test (k H : Type u) [CommRing k] [Ring H] [Bialgebra k H] (n : ℕ) :
    Strings (Modules k H) n := (tuples _ n).functor.obj (regulars k H n)

/-- Value of a natural endomorphism on the product of units in the regular modules. -/
def read (s : Cochains U (Fin (n+1))) : power k H n :=
  (carrier k H n).symm ((s.asHom.app (test k H n)).hom (vector k H n))

@[simp] theorem read_representation (x : power k H n) :
    read (representation k H 𝒱 n x) = x := by
  unfold read test
  rw [representation_app]
  exact (congrArg (carrier k H n).symm (action_vector x)).trans
    ((carrier k H n).symm_apply_apply x)

theorem read_injective :
    Function.Injective (read (k := k) (H := H) (n := n)) := by
  intro s t h
  have p := (carrier k H n).symm.injective h
  apply word_ext
  intro X
  apply ModuleCat.hom_ext
  apply generated X
  intro f
  let v := (tuples 𝒞 n).functor.map f
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (s.asHom.naturality v)) (vector k H n)).trans
    ((congrArg ((evaluated U n).map f).hom p).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (t.asHom.naturality v)) (vector k H n)).symm)

/-- The explicit inverse acts on each letter independently. -/
@[simp] theorem representation_read (s : Cochains U (Fin (n+1))) :
    representation k H 𝒱 n (read s) = s :=
  read_injective (read_representation (read s))

variable (k H n)

/-- The comparison of Proposition 7(1) in degree n. -/
def equiv : power k H n ≃ₐ[k] Cochains U (Fin (n+1)) where
  __ := representation k H 𝒱 n
  invFun := read
  left_inv := read_representation
  right_inv := representation_read

theorem equiv_app (x : power k H n) (X : Fin n → 𝒞) :
    (equiv k H n x).asHom.app ((tuples _ n).functor.obj X) = (action X x).asHom :=
  representation_app x X

theorem equiv_symm (s : Cochains U (Fin (n+1))) : (equiv k H n).symm s = read s := rfl

end CatLib.ModuleObjects.Diagonal.Bar
