/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:22:57 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # Frobenius divisibility and its spherical form

These are the two formulations in Theorem 1.1 of Sebastian Burciu and Sébastien Palcoux,
*Frobenius divisibility for fusion categories and their module categories*
(Hexagon 2612.01644v2). The intrinsic formulation quantifies over all
double-dual comparisons. A fusion category has such comparisons on simples
by `FusionCenter.simpleDoubleDualIso`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter

/-- The intrinsic assertion `D² / |X|² ∈ integralClosure ℤ ℂ` for every simple `X`.
Here `s` is a family of comparisons on the representatives used in the sum for `D`,
and `u` compares `X` to its double dual. -/
def Divisibility (C : Type*) [Category* C] [FusionCategory ℂ C] : Prop :=
  ∀ (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X),
      IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u)

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- For a spherical pivot `p`, ask that the dimension of each simple divide
the sum of squares of the simple dimensions in the algebraic integers. -/
def SphericalDivisibility [Fintype (SimpleClass C)] (p : PivotalStructure C) : Prop :=
  ∀ (X : C) [Simple X], IsIntegral ℤ
    ((∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / pivotalDimension ℂ p X)

/-- Spherical duality gives `|X|² = d(X)²` with any comparison on a simple `X`. -/
theorem squaredNorm_eq_pivotal_sq (p : PivotalStructure C) (hs : p.IsSpherical)
    {X : C} [Simple X] (u : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso ℂ u = pivotalDimension ℂ p X ^ 2 := by
  rw [squaredNormOfIso_independent ℂ u (p.iso.app X)]
  apply squaredNorm_of_balanced
  exact (hs X).trans (congrArg leftQuantumTrace
    (pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) X))

/-- For a spherical category the two assertions are equivalent by taking
the square of `D / d(X)` and using integral closedness under square roots. -/
theorem divisibility_iff_spherical [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    Divisibility C ↔ SphericalDivisibility p := by
  constructor
  · intro h X _
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [div_pow, ← intrinsic_eq_spherical (simpleDoubleDualIso ℂ) p hs,
      ← squaredNorm_eq_pivotal_sq p hs (X := X) (p.iso.app X)]
    exact h _ X _
  · intro h s X _ u
    rw [intrinsic_eq_spherical s p hs, squaredNorm_eq_pivotal_sq p hs u, ← div_pow]
    exact (h X).pow 2

end CatLib.Frobenius
