/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Modular
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
open CatLib
/-! # Gauss sums and the central charge of a pre-modular category -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

section GaussSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

end GaussSum

section CentralCharge

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The ribbon structure `θ` of a pre-modular category over a field `k` is positive for an
embedding `φ` of `k` into `ℂ` when `φ` maps the dimension of every simple object with respect to
`θ` to a positive real number: for each isomorphism class of simple objects, the image under
`φ` of the dimension of its chosen representative is a positive real number.  The dimensions
of a ribbon structure are those of the spherical structure that it defines, and positivity of
the twist is positivity of that structure.

Convention: the spherical structure of the source is given here by the ribbon structure `θ` of a pre-modular category, whose dimensions are those of `ribbonScalarDim`; the source's embedding, of the real cyclotomic numbers of `k` into `ℝ`, is the restriction of `φ`.

See more: dgno-braided-fusion-i p.11 -/
def IsPositiveTwist (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsPremodular k θ ∧
    ∀ a : SimpleClass C, ∃ r : ℝ, 0 < r ∧ φ (ribbonScalarDim k θ a.rep) = (r : ℂ)

end CentralCharge

section AdditiveCentralCharge

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

end AdditiveCentralCharge

end CatLib.TensorCategory
