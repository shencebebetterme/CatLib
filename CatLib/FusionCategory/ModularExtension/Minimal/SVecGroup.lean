/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/ModularExtension/Minimal/Classes.lean.
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.Classes
public import CatLib.FusionCategory.ModularExtension.Relative.Minimality
public import CatLib.FusionCategory.ModularExtension.Relative.Group
public import CatLib.FusionCategory.ModularExtension.Relative.OverSVec
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The group of minimal extensions of super vector spaces

Lan–Kong–Wen, Theorems 4.25 and 4.26. On minimal extensions of `sVec`
the relative product over the symmetric base can be computed by diagonal
fermion condensation. The braiding invariant converts this group operation
into multiplication of sixteenth roots of unity.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory
open CategoryTheory FusionCategory Sixteen
set_option backward.isDefEq.respectTransparency false

/-- The target of a fermionic relative product is automatically minimal. -/
theorem IsRelativeProductOverSVec.isMinimalExtension
    {B : Type*} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] [AdmitsFusion ℂ B]
    {A : MinimalExtension B} {D : MinimalExtension (SVec ℂ)}
    {Z : Type*} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
    [BraidedCategory Z] {j : B ⥤ Z} [j.Braided] (h : IsRelativeProductOverSVec A.ι D.ι j) :
    IsMinimalExtension j := by
  obtain ⟨_, _, p⟩ := (isRelativeProductOverSVec_iff_exists_isRelativeProduct.{_,_,0}
    A.isMinimalExtension D.isMinimalExtension).mp h
  exact p.isMinimalExtension

namespace MinimalExtension
variable {A B R : MinimalExtension (SVec ℂ)}

/-- The braiding invariant of a relative product, computed on representatives. -/
theorem invariantRoot_mul_of_product (h : IsRelativeProductOverSVec A.ι B.ι R.ι) :
    R.invariantRoot = A.invariantRoot * B.invariantRoot := by
  have hd := isRelativeProductOverSVec_iff_isDiagonalCondensation_fermion.mp h
  exact invariantRoot_eq (hd.isInvariant_mul A.isMinimalExtension B.isMinimalExtension
    R.isMinimalExtension A.isInvariant_invariantRoot B.isInvariant_invariantRoot)

/-- The group product has a representative given by diagonal condensation. -/
theorem exists_product_overSVec (A B : MinimalExtension (SVec ℂ)) :
    ∃ R : MinimalExtension (SVec ℂ), IsRelativeProductOverSVec A.ι B.ι R.ι ∧
      A.cls * B.cls = R.cls := by
  let s := MugerCenterEmbedding.id ℂ (SVec ℂ)
  obtain ⟨R,h⟩ := FusionCategory.exists_isRelativeProduct s A B
  exact ⟨R, (isRelativeProductOverSVec_iff_exists_isRelativeProduct.{_,_,0}
    (j := R.ι) A.isMinimalExtension B.isMinimalExtension).mpr ⟨s.F, inferInstance, h⟩,
    productEquiv_cls (s := s) (X := A) (G := B) (Y := R) h⟩

/-- The classifying bijection preserves the relative product group law. -/
def invariantRootEquiv : MinimalMext (SVec ℂ) ≃* rootsOfUnity 16 ℂ where
  toEquiv := classEquiv
  map_mul' x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro A B
    obtain ⟨R,h,e⟩ := exists_product_overSVec A B
    change classEquiv (A.cls * B.cls) = A.invariantRoot * B.invariantRoot
    rw [e]
    exact invariantRoot_mul_of_product h

@[simp] theorem invariantRootEquiv_cls (A : MinimalExtension (SVec ℂ)) :
    invariantRootEquiv A.cls = A.invariantRoot := rfl

/-- Every diagonal realization computes the same multiplication on classes. -/
theorem mul_eq_of_product_overSVec (h : IsRelativeProductOverSVec A.ι B.ι R.ι) :
    A.cls * B.cls = R.cls := by
  apply invariantRootEquiv.injective
  rw [map_mul]
  exact (invariantRoot_mul_of_product h).symm

/-- The identity class is exactly the canonical embedding into the Drinfeld center. -/
theorem cls_eq_one_iff (A : MinimalExtension (SVec ℂ)) :
    A.cls = 1 ↔ LinearBraidedEquivalence.Over ℂ (Center.ofBraided (SVec ℂ)) A.ι := by
  let U := ofFunctor _ isMinimalExtension_ofBraided_sVec
  have u : U.cls = 1 := by
    apply invariantRootEquiv.injective
    rw [map_one]
    exact invariantRoot_eq (E := U) isInvariant_ofBraided_sVec
  rw [← u, eq_comm, MinimalMext.mk_eq_iff]
  rfl

/-- The sixteen classes form a cyclic group under the relative product. -/
def cyclicEquiv : MinimalMext (SVec ℂ) ≃* Multiplicative (ZMod 16) :=
  invariantRootEquiv.trans ((zmodCyclicMulEquiv (rootsOfUnity.isCyclic ℂ 16)).symm.trans
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr (Complex.card_rootsOfUnity 16)).toAddEquiv))

end MinimalExtension
end CatLib.TensorCategory
