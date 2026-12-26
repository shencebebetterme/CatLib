/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Structure
public import CatLib.TensorCategory.Pivotal.Chosen

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Dimensions and Hopf link pairings for a natural automorphism -/

universe v₂ u₂ v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- The dimension of an object `X` with respect to `θ`: the trace of its identity morphism.

Convention: the dimension belongs to `ψ = u ∘ θ`, the spherical structure of the source when `θ` is a ribbon structure; the hypothesis on `θ` is dropped, the same trace being taken for every automorphism `θ` of the identity functor.

See more: egno-tensor-categories p.237 -/
def ribbonDim {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  ribbonTrace θ (𝟙 X)

/-- The entry `s_{X,Y} = Tr(c_{Y,X} ∘ c_{X,Y})` of the S-matrix, for arbitrary objects `X`,
`Y`: the trace with respect to `θ` of the double braiding on `X ⊗ Y`, an endomorphism of the
unit object.

Convention: the entry of the pair `(X, Y)` itself, with no dual object, as in (8.46); a source that writes `tr(c_{Y,X^*} ∘ c_{X^*,Y})` has this entry at `(X^*, Y)`. The source's hypotheses (fusion, `θ` a ribbon structure, `X`, `Y` simple) are dropped: the same trace is taken for all objects and every `θ`.

See more: egno-tensor-categories p.241 -/
def sPairing {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) : 𝟙_ C ⟶ 𝟙_ C :=
  ribbonTrace θ ((β_ X Y).hom ≫ (β_ Y X).hom)

end CatLib.TensorCategory
