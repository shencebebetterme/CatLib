/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HopfAlgebra.FrobeniusSchur.Indicator.Properties
public import CatLib.TensorCategory.Pivotal.Cabling.Properties
public import CatLib.TensorCategory.Pivotal.CyclicTrace
public import CatLib.TensorCategory.TwistScalar.Properties

@[expose] public section
/-! # The rotation of tensor powers as a braid, and its trace inside a loop -/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

end CatLib.TensorCategory

namespace FrobeniusSchur

open CatLib.TensorCategory BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The endomorphism `θ_V` of the second factor of `A ⊗ V` followed by the double braiding of
`A` and `V`. -/
def twistedMonodromy (θ : 𝟭 C ≅ 𝟭 C) (A V : C) : End (A ⊗ V) :=
  End.of <| A ◁ θ.hom.app V ≫ Pivotal.monodromy A V

/-- For a twist `θ`, the twisted double braiding of `A` and `V` is `θ_{A ⊗ V}` followed by the
inverse of `θ_A` on the first factor. -/
theorem twistedMonodromy_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (A V : C) :
    (twistedMonodromy θ A V).asHom = θ.hom.app (A ⊗ V) ≫ θ.inv.app A ▷ V := by
  have h2 : (θ.hom.app A ⊗ₘ θ.hom.app V) ≫ θ.inv.app A ▷ V = A ◁ θ.hom.app V := by
    simp [tensorHom_def', ← comp_whiskerRight]
  calc
    (twistedMonodromy θ A V).asHom = Pivotal.monodromy A V ≫ A ◁ θ.hom.app V :=
      Pivotal.monodromy_naturality_right A (θ.hom.app V)
    _ = _ := by
      rw [hθ A V, Category.assoc, Category.assoc, h2, Pivotal.monodromy, Category.assoc]

variable [RightRigidCategory C]

end FrobeniusSchur
