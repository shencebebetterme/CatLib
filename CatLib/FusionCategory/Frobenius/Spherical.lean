/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:30:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Boundedness
public import CatLib.FusionCategory.Frobenius.Reduction
public import CatLib.FusionCategory.Center.CounitSection

/-! # Reduction of intrinsic Frobenius divisibility to finite-place estimates

The only input to `divisibility_of_central_bounds` is the estimate on
diagonals of underlying central objects. The estimate is a separate
mathematical obligation, addressed in §§2–8 of Hexagon 2612.01644v2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C)

/-- The dimension `D` computed from a spherical pivot. -/
def sumSquares : ℂ := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2

/-- The diagonal estimate of §8.2 for nonzero objects coming from the center. -/
def CentralBounds : Prop :=
  ∀ Z : Center C, 𝟙 Z.1 ≠ 0 → BoundedDiagonal p Z.1 (sumSquares p)

/-- The counit of central induction provides the required occurrence of
each simple. In particular no assumption about dominance remains. -/
theorem sphericalDivisibility_of_central_bounds (h : CentralBounds p) :
    SphericalDivisibility p := by
  intro X _
  let Z := centralInductionObj ℂ X
  let i : X ⟶ Z.1 := endCounitSection ℂ X
  let q : Z.1 ⟶ X := endCounit ℂ X
  have hiq : i ≫ q = 𝟙 X := endCounitSection_counit ℂ X
  have nz : 𝟙 Z.1 ≠ 0 := by
    intro hz
    apply id_nonzero X
    rw [← hiq, ← Category.id_comp q, hz, Limits.zero_comp, Limits.comp_zero]
  exact isIntegral_of_bounded_diagonal p i q hiq (sumSquares p) (h Z nz)

/-- The uniform diagonal estimate equivalent to Theorem 1.1.
The spherical category ranges over the standard universes of the Deligne
product. The number field for each estimate is existentially quantified. -/
def AllCentralBounds : Prop :=
  ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    (q : PivotalStructure E), q.IsSpherical → CentralBounds q

/-- Theorem 1.1 conditional on the diagonal bounds. The conclusion has
no pivot, braiding, choice of number field or restriction on universes. -/
theorem divisibility_of_central_bounds (h : AllCentralBounds)
    (E : Type*) [Category* E] [FusionCategory ℂ E] : Divisibility E :=
  divisibility_of_spherical (fun F _ _ _ q hq ↦
    sphericalDivisibility_of_central_bounds q (h F q hq)) E

end CatLib.Frobenius
