/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Invariance of the S-matrix and of the dimensions of a pre-modular category under taking duals.
-/
public import CatLib.TensorCategory.RibbonDualClass
public import CatLib.TensorCategory.Modular.Properties

@[expose] public section
open CatLib
/-!
# The S-matrix and dimensions of dual classes

Let `θ` be a ribbon structure on a braided multifusion category with duals. On the classes of
simple objects, with the dual class `CatLib.SimpleClass.dual`:

* `CatLib.TensorCategory.IsRibbon.ribbonScalarDim_dual_out`: `dim X^* = dim X`;
* `CatLib.TensorCategory.IsRibbon.sMatrix_dual_dual`: `s_{X^* Y^*} = s_{XY}`.

They are the scalars of `CatLib.TensorCategory.IsRibbon.ribbonDim_dual_out` and
`CatLib.TensorCategory.IsRibbon.sPairing_dual_out`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a ribbon structure, a class of simple objects and its dual class have the same
dimension: `dim X^* = dim X`. -/
theorem IsRibbon.ribbonScalarDim_dual_out [AdmitsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x : SimpleClass C) :
    ribbonScalarDim k θ (SimpleClass.dual k x).rep = ribbonScalarDim k θ x.rep :=
  congrArg (endScalar k) (h.ribbonDim_dual_out k x)

/-- For a ribbon structure, the S-matrix is invariant under taking dual classes in both
arguments: `s_{X^* Y^*} = s_{XY}`. -/
theorem IsRibbon.sMatrix_dual_dual [AdmitsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x y : SimpleClass C) :
    sMatrix k θ (SimpleClass.dual k x) (SimpleClass.dual k y) = sMatrix k θ x y :=
  congrArg (endScalar k) (h.sPairing_dual_out k x y)

end CatLib.TensorCategory
