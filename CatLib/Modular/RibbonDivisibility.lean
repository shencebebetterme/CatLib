/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:56:55 +08:00
-/
module

public import CatLib.Modular.VerlindeOver
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Center.DimensionSquare

/-! # Divisibility for ribbon categories (EGNO 9.3.5)

Lift a simple object to the modular center. The codegree of its lift is the
square of the desired quotient, so integrality descends along the square.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]

/-- EGNO 9.3.4 in the spherical case over the standing field. The canonical
ribbon on the center has global dimension `dim(C)²`. -/
theorem sphericalCenter_dimension_square (p : PivotalStructure C) (hs : p.IsSpherical)
    [Fintype (SimpleClass (Center C))] :
    letI := fusionCategory_center k C
    ∑ b : SimpleClass (Center C), ribbonTrace k (ribbonCenterOfSpherical k p hs) b.rep (𝟙 _) ^ 2 =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) ^ 2 := by
  let := fusionCategory_center k C
  exact center_ribbon_globalDimension_square_over k p (ribbonCenterOfSpherical k p hs)
    (centerBraidingTwist_induced p) fun i =>
      congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm

/-- Each central simple has dimension dividing the global dimension of
the base in the algebraic integers. This is the divisibility assertion
of the spherical class equation, EGNO 9.3.7. -/
theorem sphericalClass_divisibility (p : PivotalStructure C) (hs : p.IsSpherical)
    (Z : Center C) [Simple Z] :
    IsIntegral ℤ ((∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) /
      pivotalDimension k p Z.1) := by
  let := FusionCategory.center k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let z := ribbonCenterOfSpherical k p hs
  have dim : ribbonSimpleDimensionOver k z (SimpleClass.of Z) = pivotalDimension k p Z.1 := by
    let e := (Center.forget C).mapIso (SimpleClass.repOfIso Z)
    rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver k z,
      centerDimension_eq_pivotalDimension_over k p z (centerBraidingTwist_induced p)]
    exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (pivotalDimension_iso p e)
  have square : (∑ b : SimpleClass (Center C), ribbonSimpleDimensionOver k z b ^ 2) =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) ^ 2 := by
    simpa only [ribbonTrace_id_eq_ribbonSimpleDimensionOver] using
      sphericalCenter_dimension_square k p hs
  have integral := ribbonCodegree_isIntegral_over k z
    (centerRibbon_isModular_over k p hs) (SimpleClass.of Z)
  rw [dim, square, ← div_pow] at integral
  exact integral.of_pow (by decide : 0 < 2)

/-- For every simple object of a ribbon fusion category the ratio
`dim(C) / dim(X)` is integral over ℤ. The braiding may be degenerate. -/
theorem ribbonDimension_div_simple [BraidedCategory C] (r : RibbonStructure C)
    (X : C) [Simple X] :
    IsIntegral ℤ ((∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) /
      ribbonTrace k r X (𝟙 X)) := by
  let A := (Center.ofBraided C).obj X
  let : Simple ((Center.forget C).obj A) := inferInstanceAs (Simple X)
  let : Simple A := (Center.forget C).simple_of_simple_obj A
  rw [ribbonTrace_id_eq_pivotalDimension]
  exact sphericalClass_divisibility k r.toBraidingTwist.toPivotal r.isSpherical A

end CatLib.FusionCenter
