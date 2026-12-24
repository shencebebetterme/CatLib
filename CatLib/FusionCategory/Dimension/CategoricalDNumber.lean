/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:52:28 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CanonicalDimensions
public import CatLib.Modular.SphericalDNumber
public import CatLib.NumberTheory.DNumberOperations

/-! # Ostrik's d-number theorems for intrinsic dimensions

The modular datum of the spherical center controls the normalization and
the dimensions of its simples. Apply this to the canonical sphericalization.
The normalization yields the global dimension result. When the original
category is braided, the braiding supplies central lifts for the simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] CanonicalCover.fusion CanonicalCover.braiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C]

omit [CharZero k] in
/-- The intrinsic dimension agrees with the square-sum in any spherical
structure, independently of all choices of simple comparisons. -/
theorem intrinsic_eq_spherical_over [Fintype (SimpleClass C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    categoricalDimOfIso k s = ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
  rw [categoricalDimOfIso_eq_pivotal_sum k p s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm
  rw [h, sq]

local notation "D" => CanonicalCover.Cover k C

/-- Ostrik, Corollary 1.4. The intrinsic global dimension of a fusion
category generates a Galois-invariant ideal. -/
theorem categoricalDimOfIso_isDNumber
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    IsDNumberIn (categoricalDimOfIso k s) := by
  let := SimpleClass.fintype k D
  let t := simpleDoubleDualIso (C := D) k
  let p := CanonicalCover.pivotal (C := C) k
  have hs := CanonicalCover.pivotal_isSpherical (C := C) k
  have h := spherical_dimension_isDNumber k p hs
  rw [← intrinsic_eq_spherical_over k t p hs, CanonicalCover.categoricalDimension_twice k s t] at h
  apply IsDNumberIn.of_nat_mul (n := 2) (by decide)
  · unfold categoricalDimOfIso
    exact IsIntegral.sum _ fun i _ => CanonicalCover.squaredNorm_integral k i (s i)
  simpa only [Nat.cast_ofNat] using h

/-- Ostrik, Theorem 1.8. For every simple of a braided fusion category
the squared norm is a d-number. No pivotal structure, nondegeneracy
or choice of ribbon twist is required. -/
theorem braided_squaredNorm_isDNumber [BraidedCategory C] (X : C) [Simple X]
    (t : X ≅ (doubleDual C).obj X) : IsDNumberIn (squaredNormOfIso k t) := by
  let := SimpleClass.fintype k C
  let s := simpleDoubleDualIso k (SimpleClass.of X)
  obtain ⟨A,sa,_,e⟩ := CanonicalCover.exists_simple_dimension k _ s
  rw [← squaredNormOfIso_congr k (SimpleClass.repOfIso X) s t, e]
  exact (braided_spherical_dimension_isDNumber k _ (CanonicalCover.pivotal_isSpherical k) A).pow 2

end CatLib.FusionCenter
