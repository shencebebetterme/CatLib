/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.Ribbon.
-/
module
public import CatLib.TensorCategory.Ribbon

@[expose] public section
/-! # Twists and ribbon structures on braided monoidal categories -/

universe v₂ u₂ v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A functor `F : C ⥤ D` between braided monoidal categories carries an automorphism `θ` of
the identity functor of `C` to an automorphism `θ'` of the identity functor of `D` when
`F(θ_X) = θ'_{F(X)}` for every object `X`. -/
def PreservesTwist {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) : Prop :=
  ∀ X : C, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)

end CatLib.TensorCategory
