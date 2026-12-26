/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.TensorCat.Ribbon.
-/
module
public import Canon.TensorCat.Ribbon

@[expose] public section
/-! # Twists and ribbon structures on braided monoidal categories -/

universe v₂ u₂ v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A functor `F : C ⥤ D` between braided monoidal categories carries an automorphism `θ` of
the identity functor of `C` to an automorphism `θ'` of the identity functor of `D` when
`F(θ_X) = θ'_{F(X)}` for every object `X`. -/
def PreservesTwist {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) : Prop :=
  ∀ X : C, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)

/-- A braided monoidal functor `F : C ⥤ D` between ribbon categories, that is, braided monoidal
categories with duals and ribbon structures `θ` and `θ'`, is a ribbon functor (it preserves the
ribbon structure) when it carries the twist of every object to the twist of its image:
`F(θ_X) = θ'_{F(X)}`.

Convention: the ribbon structures of the two categories are the arguments `θ` and `θ'`; that both are ribbon structures is part of the notion, which is therefore false when one of them is not a ribbon structure.

See more: egno-tensor-categories p.233 -/
def IsRibbonFunctor {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (F : C ⥤ D) [F.Braided] (θ : 𝟭 C ≅ 𝟭 C)
    (θ' : 𝟭 D ≅ 𝟭 D) : Prop :=
  IsRibbon θ ∧ IsRibbon θ' ∧ PreservesTwist F θ θ'

end TensorCat
