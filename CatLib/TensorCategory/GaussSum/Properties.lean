/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.GaussSum.
-/
module
public import CatLib.TensorCategory.GaussSum
public import CatLib.TensorCategory.Modular.Properties

@[expose] public section
open CatLib
/-! # Gauss sums and the central charge of a pre-modular category -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

section GaussSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The sum `∑ θ_X^ε · dim(X)^2` over the isomorphism classes of simple objects, for an
automorphism `θ` of the identity functor and a sign `ε = ±1`: the twist and the dimension of a
class are read as scalars on its chosen representative, and the sum is that of the non-zero
terms when these are finitely many (`0` otherwise). -/
noncomputable def gaussSumAux (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) : k :=
  ∑ᶠ a : SimpleClass C, twistScalar k θ a.rep ^ (ε : ℤ) * ribbonScalarDim k θ a.rep ^ 2

open Classical in
/-- The Gauss sum `τ^ε(C) = ∑ θ_X^ε · dim(X)^2` of a pre-modular category `C` with ribbon
structure `θ`, for a sign `ε = ±1`.  The sum runs over the isomorphism classes of simple
objects; the twist `θ_X` and the dimension `dim(X)` are read as scalars on the chosen
representative of a class.  So `gaussSum k θ 1` is `τ^+` and `gaussSum k θ (-1)` is `τ^-`.

Convention: the value is `0` when `C` with `θ` is not pre-modular. In a pre-modular category the sum is finite; for `ε = -1` the inverse of a twist scalar `0`, the default of `twistScalar`, is `0`, which does not occur over an algebraically closed field: there no twist scalar of a simple object is `0`.

See more: egno-tensor-categories p.246
See more: dgno-braided-fusion-i p.65 -/
noncomputable def gaussSum (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) : k :=
  if IsPremodular k θ then gaussSumAux k θ ε else 0

end GaussSum

section CentralCharge

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

end CentralCharge

section AdditiveCentralCharge

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

end AdditiveCentralCharge

end CatLib.TensorCategory
