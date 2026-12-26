/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The transport of realised algebroids along weak equivalences of Morita contexts with one object.
-/
public import CatLib.TwoCategory.Classification.Frames.Realized

@[expose] public section
/-!
# Transport of algebroids

The realised algebroids in a Morita context with one object form a category, and weak equivalences
carry them to realised algebroids.  They lift back along weak equivalences that are surjective on
objects and 1-morphisms.  Complete contexts have no weak equivalences that reach other objects.

## Main definitions

* `RealizedAlgebroid.transport θ`: the images of realised algebroids along `θ`.
* `isComplete`: the complete Morita contexts with one object.
* `CompleteAlgebroids k J`: families of realised algebroids in complete contexts.
-/

universe u

open CategoryTheory CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k] {z z' : BimoduleContext k 0}

namespace RealizedAlgebroid

/-- Morphisms of realised algebroids in one context are maps of the elements. -/
instance : Category (RealizedAlgebroid z) where
  Hom A B := {φ : A.index → B.index // A.toAlgebroid = B.toAlgebroid.restrict φ}
  id A := ⟨id, rfl⟩
  comp f g := ⟨g.1 ∘ f.1, f.2.trans (congrArg (Algebroid.restrict f.1) g.2)⟩

/-- The images of realised algebroids along a weak equivalence. -/
def transport (θ : z ⟶ z') : RealizedAlgebroid z ⥤ RealizedAlgebroid z' where
  obj A := ⟨A.index, A.nonempty, A.toAlgebroid.map θ.1.functor, .map θ A.isRealized⟩
  map f := ⟨f.1, congrArg (Algebroid.map θ.1.functor) f.2⟩

end RealizedAlgebroid

/-- A Morita context with one object is *complete* if weak equivalences out of it reach all objects
up to equivalence. -/
def isComplete : ObjectProperty (BimoduleContext k 0) := fun z =>
  ∀ ⦃z' : BimoduleContext k 0⦄ (θ : z ⟶ z') (y : (gray z').hom 0 0),
    ∃ x : (gray z).hom 0 0, Nonempty (Bicategory.Equivalence (θ.1.functor.obj 0 0 x) y)

variable (k)

/-- Families of realised algebroids in complete contexts. -/
abbrev CompleteAlgebroids (J : Type) : Type (u + 1) :=
  (isComplete.inverseImage (CornerAlgebroids.forget k J)).FullSubcategory

/-- The underlying complete contexts. -/
def forgetComplete (J : Type) : CompleteAlgebroids k J ⥤ (isComplete (k := k)).FullSubcategory :=
  isComplete.lift (ObjectProperty.ι _ ⋙ CornerAlgebroids.forget k J) fun X => X.property

end CatLib.HigherCategory.MultifusionClassification
