/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Tannaka.Parity
public import CatLib.TwoCategory.Classification.Superspace
public import CatLib.Models.GradedVec.Scalar.SuperLine
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

@[expose] public section
/-!
# The parity automorphism of super vector spaces

The parity automorphism multiplies the even part of a super vector space by `1` and the odd part
by `-1`.  It is a monoidal involutive automorphism of the identity functor: the generator of the
automorphisms of the identity in `Aut^br(sVect)`.

## Main definitions

* `CatLib.Parity E`: monoidal involutive automorphisms of the identity of `E`.
* `CatLib.TwoCategory.parity k`: the parity automorphism of `sVect`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace CatLib

/-- Forget the monoidal structure when constructing the action on the nerve. -/
def Parity.toIdInvolution {E : Type u} [Category.{v} E] [MonoidalCategory E] (p : Parity E) :
    TwoCategory.IdInvolution E where
  app := p.app
  naturality := p.natural
  square := p.square

namespace TwoCategory

open CatLib.TensorCategory CatLib.TensorCategory.VecG

variable (k : Type w) [Field k]

/-- The parity automorphism `(-1)^f` of the category of super vector spaces: multiplication of
each homogeneous basis vector of degree `a` by `(-1)^a`.

See more: dhjnppry-classification-fusion-2 p.8 -/
def parity : Parity (VecG.superVec k) where
  app := (parityMap k).app
  natural := fun f => (parityMap k).naturality f
  square := parityMap_comp_self k
  tensor := parityMap_tensor k

end TwoCategory
end CatLib
