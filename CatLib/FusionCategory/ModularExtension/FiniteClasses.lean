/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:28:55 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.MinimalClasses
public import CatLib.FusionCategory.ModularExtension.Relative.DimensionCriterion
public import CatLib.FusionCategory.Finiteness.BraidedRank
public import CatLib.FusionCategory.Finiteness.TensorFunctors
public import CatLib.TensorCategory.MugerCenterDim

/-! # Finiteness of minimal nondegenerate extensions

A minimal extension has Frobenius–Perron dimension equal to that of the base
times that of its Müger center. There are only finitely many braided classes
of targets of that dimension. For each target the marked inclusions give only
finitely many classes by Ocneanu rigidity for tensor functors.

This gives the finiteness step of quantum-topology R1457 (4934c65) for any
braided fusion category over ℂ, without a twist or a choice of spherical structure.
-/

public section
namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]

/-- Minimal extensions of a fixed braided fusion category form a finite set
up to linear braided equivalence over the base. -/
theorem finite_minimalMext : Finite (MinimalMext C) := by
  classical
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := C)).some
  let := AdmitsFusion.withDuals ℂ C
  let := isFusion_mugerCenter ℂ (C := C)
  let M (x : MinimalMext C) : MinimalExtension C := x.out
  let D (x : MinimalMext C) := (M x).carrier
  let S := LinearBraidedEquivalence.familySetoid ℂ D
  have h : Finite (Quotient S) := by
    apply (finite_braided_quotient_iff_bounded_dimension ℂ D).mpr
    refine ⟨fusionGlobalFPDim (C := C) ℂ *
      fusionGlobalFPDim (C := (mugerCenter C).FullSubcategory) ℂ, fun x => ?_⟩
    have e : mugerCenter C = (mugerCenter C).ι.essImage := by
      ext X
      exact ⟨fun hx => ⟨⟨X, hx⟩, ⟨Iso.refl X⟩⟩, fun ⟨Y, ⟨u⟩⟩ =>
        (mugerCenter C).prop_of_iso u Y.property⟩
    have m := (M x).isMinimalExtension
    exact ((isMinimalExtension_iff_FPdimCat_eq _ e (M x).ι m.hasTrivialMugerCenter).mp m).le
  by_contra hinf
  have : Infinite (MinimalMext C) := not_finite_iff_infinite.mp hinf
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber (Quotient.mk S)
  let I := {x : MinimalMext C // Quotient.mk S x = q}
  have equiv (i : I) : Nonempty (LinearBraidedEquivalence ℂ (D i.val) (D q.out)) :=
    Quotient.exact (i.property.trans q.out_eq.symm)
  let F (i : I) := (equiv i).some.equiv.functor
  let T (i : I) := (M i.val).ι ⋙ F i
  have fin : Finite I := by
    apply finite_of_pairwise_tensorFunctors ℂ T
    intro i j e he
    apply Subtype.ext
    have comparison : LinearBraidedEquivalence.Over ℂ (M i.val).ι (M j.val).ι :=
      ((LinearBraidedEquivalence.Over.comp_equivalence (k := ℂ) (M i.val).ι
        (F i)).trans (.of_iso e)).trans
        (LinearBraidedEquivalence.Over.comp_equivalence (M j.val).ι (F j)).symm
    exact i.val.out_eq.symm.trans ((MinimalMext.mk_eq_iff.mpr comparison).trans j.val.out_eq)
  exact hq.not_finite fin

end CatLib.TensorCategory
