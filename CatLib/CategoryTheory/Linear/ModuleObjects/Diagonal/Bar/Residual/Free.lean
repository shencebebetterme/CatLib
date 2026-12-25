/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:47:25 +08:00
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.Data.Int.Cast.Lemmas


/-! # The free algebra on a unit and an element

Use separate names for the carrier and the ordinary monoid algebra. The coalgebra
will make the second generator primitive, while the first remains group-like.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Residual
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
open Multiplicative
variable {k : Type u} [CommRing k]

abbrev Words := Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℕ)

/-- Integer powers of the invertible letter. -/
def shift : Multiplicative ℤ →* Words := Monoid.Coprod.inl

/-- The non-invertible letter. -/
def letter : Words := Monoid.Coprod.inr (ofAdd (1 : ℕ))

/-- A free product of a Laurent algebra and a polynomial algebra. -/
def Free (k : Type u) [CommRing k] := MonoidAlgebra k Words

instance : Ring (Free k) := inferInstanceAs (Ring (MonoidAlgebra k Words))
instance : Algebra k (Free k) := inferInstanceAs (Algebra k (MonoidAlgebra k Words))

variable (k) in
def word : Words →* Free k := MonoidAlgebra.of k Words

variable (k) in
def g : (Free k)ˣ := ((word k).comp shift).toHomUnits (ofAdd 1)

variable (k) in
def x : Free k := word k letter

variable {A : Type v} [Ring A] [Algebra k A]

/-- Arbitrary choices of the unit and the element define an algebra map. -/
def evaluate (a : Aˣ) (b : A) : Free k →ₐ[k] A :=
  MonoidAlgebra.lift k A Words <| Monoid.Coprod.lift
    ((Units.coeHom A).comp (zpowersHom Aˣ a)) (powersHom A b)

@[simp] theorem evaluate_g (a : Aˣ) (b : A) :
    evaluate (k := k) a b (g k) = a := by
  change MonoidAlgebra.lift k A Words _ (MonoidAlgebra.of k Words
    (Monoid.Coprod.inl (ofAdd (1 : ℤ)))) = _
  rw [MonoidAlgebra.lift_of]
  simp

@[simp] theorem evaluate_x (a : Aˣ) (b : A) :
    evaluate (k := k) a b (x k) = b := by
  change MonoidAlgebra.lift k A Words _ (MonoidAlgebra.of k Words
    (Monoid.Coprod.inr (ofAdd (1 : ℕ)))) = _
  rw [MonoidAlgebra.lift_of]
  simp

theorem hom_ext {f h : Free k →ₐ[k] A} (hg : f (g k) = h (g k)) (hx : f (x k) = h (x k)) :
    f = h :=
  (MonoidAlgebra.lift k A Words).symm.injective <|
    Monoid.Coprod.hom_ext (MonoidHom.ext_mint hg) (MonoidHom.ext_mnat hx)

end CatLib.ModuleObjects.Diagonal.Bar.Residual
