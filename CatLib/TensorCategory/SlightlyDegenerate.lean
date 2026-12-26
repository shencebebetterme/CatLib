/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TensorCategory.Functor.Equivalence
public import CatLib.TensorCategory.SuperVec

@[expose] public section
open CatLib
/-!
# Slightly degenerate braided fusion categories

The Müger centre `C'` of a braided fusion category `C` is the full subcategory of the objects
that centralize every object of `C`; it is a symmetric fusion category.  The category `C` is
non-degenerate when `C'` is trivial, and it is slightly degenerate when `C'` is as small as a
non-trivial centre without bosons can be: the category `sVec` of super vector spaces.

## Main definition

* `CatLib.TensorCategory.IsSlightlyDegenerate k C`: the Müger centre of the braided fusion category `C`
  over `k` is braided equivalent to the category `CatLib.TensorCategory.SuperVec k` of super vector spaces.
-/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A braided fusion category `C` over a field `k` is slightly degenerate when its Müger
centre `C'`, the full braided subcategory of the objects of `C` that centralize every object
of `C`, is equivalent to the category `sVec` of super vector spaces over `k` as a symmetric
fusion category: some braided tensor functor from `C'` to `CatLib.TensorCategory.SuperVec k` is an
equivalence of categories.

Convention: the field `k` may be any field, not only an algebraically closed one of characteristic `0`; in characteristic `2`, outside the source's domain, the braiding of `CatLib.TensorCategory.SuperVec k` is the exchange of the two factors without sign.

See more: egno-tensor-categories p.335
See more: eno-weakly-group-theoretical p.6
See more: egno-tensor-categories p.335
See more: eno-weakly-group-theoretical p.6 -/
def IsSlightlyDegenerate (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C] : Prop :=
  IsBraidedEquivalent k (mugerCenter C).FullSubcategory (SuperVec k).1

end CatLib.TensorCategory
