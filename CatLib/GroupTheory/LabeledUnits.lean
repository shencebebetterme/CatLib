/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:44:09 +08:00
-/
module

public import Mathlib.Algebra.Group.Defs

/-! # Recovering a group of labels inside a monoid

An injective family closed under multiplication, with specified unit
and left inverses, inherits a group law. This applies both to an
integral fusion basis and to a family of normalized rows of scalars.
-/

@[expose] public section
namespace CatLib

variable {I M : Type*}

/-- Use a labeled family of units with a prescribed product and inverse.
The ambient multiplication need only be a monoid operation. -/
@[instance_reducible] def groupOfLabeledUnits [Monoid M] (f : I → M)
    (hf : Function.Injective f) (u : I) (m : I → I → I) (v : I → I)
    (hu : f u = 1) (hm : ∀ i j, f (m i j) = f i * f j) (hv : ∀ i, f (v i) * f i = 1) :
    Group I where
  one := u
  mul := m
  inv := v
  one_mul i := hf <| by
    change f (m u i) = _
    rw [hm,hu,one_mul]
  mul_one i := hf <| by
    change f (m i u) = _
    rw [hm,hu,mul_one]
  mul_assoc i j l := hf <| by
    change f (m (m i j) l) = f (m i (m j l))
    simp only [hm,mul_assoc]
  inv_mul_cancel i := hf <| by
    change f (m (v i) i) = f u
    rw [hm,hv,hu]

/-- Commutativity is inherited from the ambient multiplication. -/
@[instance_reducible] def commGroupOfLabeledUnits [CommMonoid M] (f : I → M)
    (hf : Function.Injective f) (u : I) (m : I → I → I) (v : I → I)
    (hu : f u = 1) (hm : ∀ i j, f (m i j) = f i * f j) (hv : ∀ i, f (v i) * f i = 1) :
    CommGroup I where
  toGroup := groupOfLabeledUnits f hf u m v hu hm hv
  mul_comm i j := hf <| by
    change f (m i j) = f (m j i)
    rw [hm,hm,mul_comm]

end CatLib
