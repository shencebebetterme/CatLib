/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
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

* `CatLib.TwoCategory.MonoidalInvolution E`: monoidal involutive automorphisms of the identity of `E`.
* `CatLib.TwoCategory.parity k`: the parity automorphism of `sVect`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace CatLib.TwoCategory

/-- An involutive automorphism of the identity functor of a monoidal category that is monoidal.

See more: standard textbooks -/
structure MonoidalInvolution (E : Type u) [Category.{v} E] [MonoidalCategory E] where
  /-- The underlying automorphism. -/
  toIdInvolution : IdInvolution E
  /-- It is monoidal. -/
  tensor (X Y : E) :
    toIdInvolution.app (X ⊗ Y) = (toIdInvolution.app X ⊗ₘ toIdInvolution.app Y)
  /-- It is the identity at the unit. -/
  unit : toIdInvolution.app (𝟙_ E) = 𝟙 (𝟙_ E)

namespace MonoidalInvolution

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] (θ : MonoidalInvolution E)

/-- The automorphism as a natural isomorphism of the identity functor. -/
def natIso : 𝟭 E ≅ 𝟭 E :=
  NatIso.ofComponents
    (fun X => ⟨θ.toIdInvolution.app X, θ.toIdInvolution.app X, θ.toIdInvolution.square X,
      θ.toIdInvolution.square X⟩)
    (fun f => θ.toIdInvolution.naturality f)

instance natIso_isMonoidal : NatTrans.IsMonoidal θ.natIso.hom where
  unit := by simp [natIso, θ.unit]
  tensor X Y := by simp [natIso, θ.tensor]

end MonoidalInvolution

open CatLib.TensorCategory CatLib.TensorCategory.VecG

variable (k : Type w) [Field k]

/-- The parity automorphism `(-1)^f` of the category of super vector spaces: multiplication of
each homogeneous basis vector of degree `a` by `(-1)^a`.

See more: dhjnppry-classification-fusion-2 p.8 -/
def parity : MonoidalInvolution (VecG.superVec k) where
  toIdInvolution := {
    app := (parityMap k).app
    naturality := fun f => (parityMap k).naturality f
    square := parityMap_comp_self k }
  tensor := parityMap_tensor k
  unit := parityMap_unit k

end CatLib.TwoCategory
