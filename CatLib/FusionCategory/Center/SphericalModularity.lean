module

public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.FusionCategory.Center.RibbonGenerators
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # Modularity of the spherical Drinfeld center over the complex numbers

The canonical center ribbon has invertible unnormalized S-matrix by the
unitarity theorem for its normalized matrix. See EGNO, Corollary 8.20.14.
-/

@[expose] public section
noncomputable section
open CategoryTheory Matrix
namespace CatLib.FusionCenter
attribute [local instance] centerRigid
open scoped Classical
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The canonical ribbon induced by a spherical pivot makes the Drinfeld center modular. -/
theorem centerRibbon_isModular (p : PivotalStructure C) (hs : p.IsSpherical) :
    letI := fusionCategory_center ℂ C
    (ribbonCenterOfSpherical ℂ p hs).IsModular ℂ := by
  let := fusionCategory_center ℂ C
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let r := ribbonCenterOfSpherical ℂ p hs
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  have unit := centerNormalizedS_unitary p hs r (centerBraidingTwist_induced p)
  have eq : centerNormalizedS p r = D⁻¹ • r.sMatrix ℂ := by
    ext i j
    change _ / D = D⁻¹ * _
    rw [div_eq_inv_mul]
  change (r.sMatrix ℂ).det ≠ 0
  intro hz
  have bad := congrArg Matrix.det unit
  rw [Matrix.det_mul, eq, Matrix.det_smul, hz, mul_zero, mul_zero, Matrix.det_one] at bad
  exact zero_ne_one bad

end CatLib.FusionCenter

namespace CatLib.SphericalFusionCategory
attribute [local instance] FusionCenter.centerRigid

/-- The Drinfeld center with its canonical spherical-center ribbon and modular structure. -/
@[instance_reducible] def modularCenter (C : Type*) [Category* C] [S : SphericalFusionCategory ℂ C] :
    ModularFusionCategory ℂ (Center C) := by
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let := PremodularCategory.ofRibbon ℂ (centerRibbon ℂ C)
  exact ModularFusionCategory.ofModular ℂ (FusionCenter.centerRibbon_isModular S.pivotal S.traceSpherical.isSpherical)

end CatLib.SphericalFusionCategory
