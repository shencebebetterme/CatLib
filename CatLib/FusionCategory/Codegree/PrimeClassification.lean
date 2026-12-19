/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:39:05 +08:00
-/
module

public import CatLib.Models.Fibonacci.MixedProduct
public import CatLib.FusionCategory.Codegree.Fibonacci
public import CatLib.FusionCategory.Codegree.PrimeNorm
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.TensorCategory.Ribbon.Spherical

/-! # Schopieray’s spherical classification at prime global norm -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory MonoidalPreadditive
open Category Limits
open scoped Classical goldenRatio
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open FusionCenter

variable {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)]

/-- Theorem 5.12. The monoidal equivalences preserve the spherical
pivots. The mixed product is taken with its unique pivotal structure. -/
theorem prime_spherical (p : PivotalStructure C) (hp : p.IsSpherical)
    (h : (absNorm (Fibonacci.mass p)).Prime) :
    IsPointedTensorCategory (C := C) ∨ Fibonacci.IsForm p ∨ Fibonacci.IsMixedProduct p := by
  let r := ribbonOfSphericalPivot ℂ p hp
  have d : Fibonacci.mass p = ∑ i : SimpleClass C, ribbonSimpleDimension r i ^ 2 :=
    intrinsic_eq_spherical _ _ r.isSpherical
  rw [d] at h
  rcases prime_global_norm r h with pt|⟨dim,_,sq⟩|⟨_,P,o⟩
  · exact .inl pt
  · exact .inr (.inr (Fibonacci.mixed_product p hp (d.trans dim) sq))
  · exact .inr (.inl (fibonacci_of_presentation p P o))

theorem prime_spherical_sum (p : PivotalStructure C) (hp : p.IsSpherical)
    (h : (absNorm (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2)).Prime) :
    IsPointedTensorCategory (C := C) ∨ Fibonacci.IsForm p ∨ Fibonacci.IsMixedProduct p := by
  apply prime_spherical p hp
  rwa [Fibonacci.mass,intrinsic_eq_spherical _ p hp]

end CatLib.Codegree
