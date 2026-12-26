/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Twists and ribbon structures on braided monoidal categories -/

universe v₂ u₂ v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- An automorphism `θ` of the identity functor of a braided monoidal category is a twist
(a balancing transformation) when `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` for all
objects `X`, `Y`, where `c` is the braiding.  Duals are not needed to state this.

See more: egno-tensor-categories p.233 -/
def IsTwist {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ∀ X Y : C, θ.hom.app (X ⊗ Y) =
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y)

/-- A twist `θ` on a braided monoidal category with duals is a ribbon structure when the dual
morphism of `θ_X` is the component of `θ` at the dual object: `(θ_X)^* = θ_{X^*}`.

See more: egno-tensor-categories p.233 -/
def IsRibbon {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsTwist θ ∧ ∀ X : C, let f := θ.hom.app X; rightAdjointMate f = θ.hom.app Xᘁ

/-- The Drinfeld morphism `u_X : X ⟶ X^**` of an object of a braided monoidal category with
duals: the composite `X ⟶ X ⊗ X^* ⊗ X^** ⟶ X^* ⊗ X ⊗ X^** ⟶ X^**` of the coevaluation of
`X^*` on the right of `X`, the braiding `c_{X,X^*}` on the first two factors, and the
evaluation of `X` on the first two factors.

See more: egno-tensor-categories p.231 -/
def drinfeldMorphism {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (X : C) : X ⟶ ((Xᘁ : C)ᘁ : C) :=
  (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
    (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ≫
    (λ_ ((Xᘁ : C)ᘁ : C)).hom

/-- The trace of an endomorphism `f : X ⟶ X` in a braided monoidal category with duals and
an automorphism `θ` of the identity functor (in use: a ribbon structure), as an endomorphism
of the unit object: the quantum trace of `ψ_X ∘ f : X ⟶ X^**`, where `ψ_X = u_X ∘ θ_X` and
`u` is the Drinfeld morphism.  Explicitly it is the composite
`𝟙 ⟶ X ⊗ X^* ⟶ X^** ⊗ X^* ⟶ 𝟙` of the coevaluation of `X`, `(ψ_X ∘ f) ⊗ id` and the
evaluation of `X^*`.

Convention: the trace belongs to `ψ = u ∘ θ`, the pivotal structure that a twist `θ` determines, spherical as in the source when `θ` is a ribbon structure; the hypothesis on `θ` is dropped, the same composite being taken for every automorphism `θ` of the identity functor.

See more: egno-tensor-categories p.237 -/
def ribbonTrace {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  quantumTraceToDoubleDual (f ≫ θ.hom.app X ≫ drinfeldMorphism X)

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
