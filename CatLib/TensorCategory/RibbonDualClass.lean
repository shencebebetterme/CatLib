/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Dimensions and traces of double braidings on the dual classes of simple objects.
-/
public import CatLib.TensorCategory.FusionRules.Properties
public import CatLib.TensorCategory.RibbonDual.Properties

@[expose] public section
open CatLib
/-!
# The trace of a ribbon structure on dual classes of simple objects

Let `θ` be a ribbon structure on a braided multifusion category with duals. For the chosen
representatives `CatLib.SimpleClass.rep` of the classes of simple objects and the dual class
`CatLib.SimpleClass.dual`, as endomorphisms of the unit object:

* `CatLib.TensorCategory.IsRibbon.ribbonDim_dual_out`: `dim X^* = dim X`;
* `CatLib.TensorCategory.IsRibbon.sPairing_dual_out`: `s_{X^* Y^*} = s_{XY}`.

These are the entries of the S-matrix and the dimensions of a pre-modular category before they
are read as scalars, so that the file sits below the definition of the S-matrix.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a ribbon structure, the representatives of a class of simple objects and of its dual
class have the same dimension, as endomorphisms of the unit object: `dim X^* = dim X`. -/
theorem IsRibbon.ribbonDim_dual_out [AdmitsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x : SimpleClass C) :
    ribbonDim θ (SimpleClass.dual k x).rep = ribbonDim θ x.rep := by
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k x ((x.rep)ᘁ : C)
  rw [ribbonDim_eq_of_iso θ e, ribbonDim_rightDual h]

/-- For a ribbon structure, the trace of the double braiding of the representatives of two
classes of simple objects is the trace of the double braiding of the representatives of their
dual classes, as endomorphisms of the unit object: `s_{X^* Y^*} = s_{XY}`. -/
theorem IsRibbon.sPairing_dual_out [AdmitsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x y : SimpleClass C) :
    sPairing θ (SimpleClass.dual k x).rep (SimpleClass.dual k y).rep =
      sPairing θ x.rep y.rep := by
  obtain ⟨ex⟩ := SimpleClass.nonempty_dual_out_iso k x ((x.rep)ᘁ : C)
  obtain ⟨ey⟩ := SimpleClass.nonempty_dual_out_iso k y ((y.rep)ᘁ : C)
  rw [sPairing_congr θ ex ey,
    sPairing_of_exactPairing h y.rep ((y.rep)ᘁ : C) x.rep ((x.rep)ᘁ : C), sPairing_symm]

end CatLib.TensorCategory
