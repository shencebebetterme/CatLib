/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:45:38 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingFiber
public import CatLib.FusionCategory.FusionMultiplicity.BraidingReconstruction

/-! # An ideal criterion for a braiding on a given monoidal structure

The associator is held fixed. Points correspond to braiding structures
on the associated category of graded spaces, before passing to any
equivalence classes.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open MvPolynomial CategoryTheory

variable {I k : Type z} {M : Type} [Fintype I] [DecidableEq I]
    [Fintype M] [DecidableEq M] [Field k] {N : Rules I M}
    (A : N.Recoupling k) (K : Type z) [Field K] [Algebra k K]

/-- Actual braidings on the extended recoupling are the points of its fiber. -/
def braidingPointEquiv :
    BraidedCategory (A.map (algebraMap k K)).Space ≃ zeroLocus K A.braidingIdeal :=
  (A.map (algebraMap k K)).braidingEquiv.trans (A.braidingSymbolsEquiv K)

/-- A field-valued point is equivalent to existence of a compatible braiding. -/
theorem braiding_nonempty_iff :
    Nonempty (BraidedCategory (A.map (algebraMap k K)).Space) ↔
      (zeroLocus K A.braidingIdeal).Nonempty :=
  (A.braidingPointEquiv K).nonempty_congr.trans Set.nonempty_coe_sort

/-- Over a fixed algebraically closed extension, properness of the ideal
detects the existence of a compatible braiding. -/
theorem braiding_nonempty_iff_ne_top [IsAlgClosed K] :
    Nonempty (BraidedCategory (A.map (algebraMap k K)).Space) ↔
      A.braidingIdeal ≠ ⊤ :=
  (A.braiding_nonempty_iff K).trans
    (Affine.polynomial_ne_top_iff_extension _ K).symm

/-- Over an algebraically closed base no field extension can create the
first braiding on a fixed recoupling. -/
theorem braiding_extension_iff [IsAlgClosed k] :
    Nonempty (BraidedCategory (A.map (algebraMap k K)).Space) ↔
      Nonempty (BraidedCategory A.Space) :=
  (A.braiding_nonempty_iff K).trans
    ((Affine.polynomial_zeroLocus_nonempty_extension_iff _ K).trans
      (A.braiding_nonempty_iff k).symm)

end CatLib.FusionMultiplicity.Rules.Recoupling
