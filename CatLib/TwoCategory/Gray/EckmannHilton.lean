/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:00:39 +08:00
-/
module

public import CatLib.TwoCategory.Gray.End
public import CatLib.TwoCategory.Gray.Unital

/-! # Eckmann–Hilton at the unit of a bicategorical tensor

A tensor pseudofunctor gives a strong monoidal multiplication on
endomorphisms, after identifying the endomorphism categories at `I ⊗ I`
and `I`. The two unit comparisons respect composition of 1-cells.
The pseudofunctor compositor then supplies a braiding on `EndMonoidal I`.

This is the part of the tensor structure used by the argument. In
particular, it requires neither strictness nor a choice of pentagonator.
For the relation with delooping see Douglas–Reutter, *Fusion 2-categories
and a state-sum invariant for 4-manifolds*, Construction 2.1.19.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
universe w v u

variable {B : Type u} [Bicategory.{w,v} B]

/-- Restrict a tensor pseudofunctor to pairs of endomorphisms at `I`. -/
def tensorEnd (T : B × B ⥤ᵖ B) (I : B) :
    EndMonoidal I × EndMonoidal I ⥤ EndMonoidal (T.obj (I,I)) :=
  onEnd T (I,I)

/-- The compositor, read in the monoidal direction, is the interchange
`T(f,g) ≫ T(h,k) ≅ T(f ≫ h,g ≫ k)`. -/
instance (T : B × B ⥤ᵖ B) (I : B) : (tensorEnd T I).Monoidal :=
  inferInstanceAs (onEnd T (I,I)).Monoidal

@[simp] theorem tensorEnd_μ (T : B × B ⥤ᵖ B) (I : B) (f g h k : I ⟶ I) :
    Functor.LaxMonoidal.μ (tensorEnd T I) (f,g) (h,k) =
      (T.mapComp (a := (I,I)) (b := (I,I)) (c := (I,I)) (f,g) (h,k)).inv := rfl

/-- The unit part of a tensor pseudofunctor. Here `compare` records the
monoidal equivalence induced on endomorphisms by identifying `I ⊗ I` with
`I`. The two restrictions of multiplication must have monoidal unitors.
This is weaker than a monoidal bicategory, and takes no crossing as input. -/
structure UnitTensor (B : Type u) [Bicategory.{w,v} B] (I : B) where
  /-- Tensor on objects, 1-cells and 2-cells with invertible compositor. -/
  tensor : B × B ⥤ᵖ B
  /-- Identify endomorphisms of the product of the units with those of the unit. -/
  compare : EndMonoidal (tensor.obj (I,I)) ⥤ EndMonoidal I
  /-- The comparison is a strong monoidal functor for horizontal composition. -/
  [monoidal : compare.Monoidal]
  /-- The comparison identifies the two categories up to equivalence. -/
  [equivalence : compare.IsEquivalence]
  /-- Both tensor restrictions at the unit are monoidally the identity. -/
  unitors : Unital (tensorEnd tensor I ⋙ compare)

namespace UnitTensor
attribute [instance] monoidal equivalence
variable {I : B} (T : UnitTensor B I)

/-- The 2-cell `f ≫ g ≅ g ≫ f` obtained by interchanging the two axes
of the tensor pseudofunctor. -/
def crossing (f g : I ⟶ I) : f ≫ g ≅ g ≫ f := T.unitors.crossing f g

/-- The endomorphisms of the unit form a braided category under horizontal
composition, with no change to the bicategory's associator or unitors. -/
@[instance_reducible] def braided : BraidedCategory (EndMonoidal I) := T.unitors.braided

/-- The installed braiding is precisely the interchange 2-cell. -/
theorem braiding_eq (f g : I ⟶ I) :
    letI := T.braided
    BraidedCategory.braiding f g = T.crossing f g := rfl

end UnitTensor
end CatLib.TwoCategory.Gray
