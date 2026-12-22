/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:33:55 +08:00
-/
module

public import CatLib.FusionCategory.LensSpace.Disk

/-! # Sphere and sphere–torus skeletons at framings one and zero -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C)

/-- The sphere in S³ has one region of Euler characteristic two,
no edges and two ball components in its complement. -/
def sphere : ℂ :=
  (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / volume p ^ 2

/-- On {pt} × S² ∪ S¹ × equator, X and Z color the disks and Y colors
the cylinder. The loop has four branches. Cutting opposite pairs gives
the Hom space below, with identity gluing around the loop. -/
def product : ℂ :=
  (∑ y : SimpleClass C, ∑ z : SimpleClass C, ∑ x : SimpleClass C,
    (Module.finrank ℂ (x.rep ⊗ y.rep ⟶ y.rep ⊗ z.rep) : ℂ) *
      pivotalDimension ℂ p x.rep * pivotalDimension ℂ p z.rep) / volume p ^ 2

theorem product_eq (hs : p.IsSpherical) : product p = 1 := by
  have row (y z : SimpleClass C) :
      (∑ x : SimpleClass C, (Module.finrank ℂ (x.rep ⊗ y.rep ⟶ y.rep ⊗ z.rep) : ℂ) *
        pivotalDimension ℂ p x.rep * pivotalDimension ℂ p z.rep) =
      pivotalDimension ℂ p y.rep ^ 2 * pivotalDimension ℂ p z.rep ^ 2 := by
    have dual : pivotalDimension ℂ p (y.repᘁ : C) = pivotalDimension ℂ p y.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs y.rep).symm
    have tr (x : SimpleClass C) :
        Module.finrank ℂ (x.rep ⊗ y.rep ⟶ y.rep ⊗ z.rep) =
          Module.finrank ℂ (x.rep ⟶ (y.rep ⊗ z.rep) ⊗ (y.repᘁ : C)) :=
      (adjointHomLinearEquiv ℂ (tensorRightAdjunction y.rep (y.repᘁ)) x.rep (y.rep ⊗ z.rep)).finrank_eq.symm
    simp_rw [tr,← Finset.sum_mul,← pivotalDimension_sum_simples,pivotalDimension_tensor,dual]
    ring
  have nz : volume p ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  rw [product,div_eq_iff (pow_ne_zero _ nz),one_mul,volume,pow_two,Finset.sum_mul_sum]
  simp_rw [row]

omit [Fintype (SimpleClass C)] in
theorem moment_one (V : C) : moment p V 1 = (Module.finrank ℂ (V ⟶ 𝟙_ C) : ℂ) := by
  rw [moment,inverseRotationIndicator,pow_zero]
  change LinearMap.trace ℂ _ LinearMap.id = _
  rw [LinearMap.trace_id]
  congr 1
  let a := adjointHomLinearEquiv ℂ (tensorRightAdjunction V (Vᘁ)) (𝟙_ C) (𝟙_ C)
  let b := Linear.homCongr ℂ (Iso.refl (𝟙_ C)) ((ρ_ (Vᘁ : C)) ≪≫ (λ_ (Vᘁ : C)).symm)
  exact (b.trans (a.trans (Linear.homCongr ℂ (λ_ V) (Iso.refl _)))).finrank_eq

variable [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))] (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
include ht

theorem sphere_surgery (hs : p.IsSpherical) : sphere p = numerator r 1 / volume p ^ 2 := by
  rw [sphere,weighted_rotation p r ht hs]
  simp_rw [moment_one,mul_comm (pivotalDimension ℂ p _),← pivotalDimension_sum_simples,
    pivotalDimension_unit,mul_one]
  rfl

theorem product_surgery (hs : p.IsSpherical) : product p = numerator r 0 / volume p ^ 2 := by
  have nz : volume p ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  rw [product_eq p hs,weighted_rotation p r ht hs]
  simp_rw [moment,← pow_two]
  change 1 = volume p * volume p / volume p ^ 2
  rw [← pow_two]
  exact (div_self (pow_ne_zero 2 nz)).symm

end CatLib.LensSpace
