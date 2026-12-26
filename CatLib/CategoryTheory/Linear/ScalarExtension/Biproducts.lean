/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite biproducts of the extension of scalars of a linear category.
-/
public import CatLib.CategoryTheory.Linear.ScalarExtension.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
/-!
# Finite biproducts in the extension of scalars

Let `C` be a `k`-linear category and `L` a commutative `k`-algebra.  The embedding of `C` in
the extension of scalars `CatLib.TensorCategory.ScalarExt k L C` is additive, so it carries biproducts to
biproducts; every finite family of objects of the extension of scalars is the image of a family
of objects of `C`, so the extension of scalars has finite biproducts when `C` has.

## Main results

* `CatLib.TensorCategory.ScalarExt.hasBiproduct`: a finite family of objects whose underlying objects have
  a biproduct has a biproduct.
* `CatLib.TensorCategory.ScalarExt.hasFiniteBiproducts`
-/

universe w w' v u

namespace CatLib.TensorCategory.ScalarExt

open CategoryTheory Limits

variable {k : Type w} [CommRing k] {L : Type w'} [CommRing L] [Algebra k L] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- A finite family of objects of the extension of scalars whose family of underlying objects
has a biproduct has a biproduct: the image of the biproduct of the underlying objects. -/
theorem hasBiproduct {J : Type} [Finite J] (F : J → ScalarExt k L C)
    [HasBiproduct fun j => (F j).obj] : HasBiproduct F :=
  HasBiproduct.mk
    ⟨(embedding k L C).mapBicone (biproduct.bicone fun j => (F j).obj),
      isBilimitOfPreserves (embedding k L C) (biproduct.isBilimit fun j => (F j).obj)⟩

/-- The extension of scalars of a category with finite biproducts has finite biproducts. -/
instance hasFiniteBiproducts [HasFiniteBiproducts C] :
    HasFiniteBiproducts (ScalarExt k L C) where
  out _ := ⟨fun F => hasBiproduct F⟩

end CatLib.TensorCategory.ScalarExt
