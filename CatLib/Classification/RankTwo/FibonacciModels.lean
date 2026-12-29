/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:37:09 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciBraided
public import CatLib.Classification.RankTwo.FibonacciTensor
public import CatLib.Models.Fibonacci.Parameters
public import CatLib.TensorCategory.Equivalence.Modular
public import CatLib.TensorCategory.GlobalDimRibbon

/-! # All Fibonacci and Yang–Lee models and the forgetful map

The concrete Galois-conjugate symbols give a category for each primitive
fifth root. Forgetting the braiding pairs a root with its inverse. The
dimension detects the pair and determines which tensor form occurs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory FusionCenter Label
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "s₅" => (Real.sqrt 5 : ℂ)
local notation "d₊" => ((5 + s₅) / 2)
local notation "d₋" => ((5 - s₅) / 2)

theorem standard_twist : twistScalar ℂ ribbon (standard.label 1) = (twist tau : ℂ) := by
  let := BraidedFusionCategory.ofExisting ℂ Category
  let e : (standard.label 1).rep ≅ tauLine := SimpleClass.repOfIso (GradedVec.line ℂ tau)
  refine twistScalar_of_iso (k := ℂ) (C := Category) ribbon (standard.label 1) e ?_
  apply FusionChannels.from_line_ext
  rfl

/-- An automorphism interchanging the two real dimensions. -/
theorem exists_yangLee : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ s₅ = -s₅ := by
  obtain ⟨σ,h,_⟩ := Split.root_exchange (b := u) (by linear_combination u_sq)
  exact ⟨σ,h⟩

namespace Conjugate
variable (σ : ℂ →+* ℂ) [RigidCategory (Category σ)]

local instance fusion : FusionCategory ℂ (Category σ) := .ofExisting ℂ _

omit [RigidCategory (Category σ)] in
/-- The numbered Grothendieck ring is fixed even when the symbols move. -/
theorem table :
    categoryTable ℂ (RankTwo.fibonacciLabels.trans (labels σ)) = RankTwo.table 1 := by
  rw [recoupling_categoryTable (recoupling.map σ)]
  exact funext₃ (by decide)

def numbering : Numbering (Category σ) := .ofTable _ (table σ)

theorem generator_twist :
    twistScalar ℂ (ribbon σ) ((numbering σ).label 1) = σ (twist tau : ℂ) := by
  let := BraidedFusionCategory.ofExisting ℂ (Category σ)
  let e : ((numbering σ).label 1).rep ≅ (show Category σ from GradedVec.line ℂ tau) :=
    SimpleClass.repOfIso (GradedVec.line ℂ tau)
  exact twistScalar_of_iso (k := ℂ) (C := Category σ) (ribbon σ) _ e (twist_line σ tau)

/-- Compute the intrinsic dimension by closing both simple ribbons. -/
theorem globalDim : TensorCategory.globalDim ℂ (Category σ) = 2 + σ (dimension tau) := by
  let := SimpleClass.fintype ℂ (Category σ)
  let := AdmitsFusion.ofExisting ℂ (Category σ)
  rw [(ribbon σ).isRibbonTwist.globalDim_eq_premodularDim ℂ,
    premodularDim_eq_sum_over ℂ (ribbon σ), ← (numbering σ).label.sum_comp, Fin.sum_univ_two]
  change ribbonSimpleDimension (ribbon σ) (labels σ vacuum) ^ 2 +
    ribbonSimpleDimension (ribbon σ) (labels σ tau) ^ 2 = _
  have sq : dimension tau ^ 2 = 1 + dimension tau := by
    unfold dimension
    linear_combination u_sq
  rw [simple_dimension,simple_dimension,← map_pow,← map_pow,sq,
    show dimension vacuum = 1 by rfl, one_pow,map_one,map_add,map_one]
  ring

theorem yangLee_globalDim (h : σ s₅ = -s₅) :
    TensorCategory.globalDim ℂ (Category σ) = d₋ := by
  rw [globalDim,yangLee_dimension σ h]
  push_cast
  ring

theorem not_equivalent (h : σ s₅ = -s₅) :
    ¬ TensorCategory.IsTensorEquivalent ℂ Fibonacci.Category (Category σ) := by
  rw [standard.tensor_iff (numbering σ),standard_globalDim,yangLee_globalDim σ h]
  exact dimensions_ne

end Conjugate

namespace Numbering
universe v w
variable {C D : Type*} [CategoryTheory.Category.{v} C] [FusionCategory ℂ C]
    [CategoryTheory.Category.{w} D] [FusionCategory ℂ D] (N : Numbering C) (M : Numbering D)
    (σ : ℂ →+* ℂ) [RigidCategory (Conjugate.Category σ)]

include N in
theorem tensor_yangLee_iff (h : σ s₅ = -s₅) :
    TensorCategory.IsTensorEquivalent ℂ C (Conjugate.Category σ) ↔
      TensorCategory.globalDim ℂ C = d₋ := by
  let := FusionCategory.ofExisting ℂ (Conjugate.Category σ)
  rw [N.tensor_iff (Conjugate.numbering σ),Conjugate.yangLee_globalDim σ h]

include N in
/-- The two representatives are independent of the choice of automorphism. -/
theorem tensor_cases (h : σ s₅ = -s₅) :
    TensorCategory.IsTensorEquivalent ℂ C Category ∨
      TensorCategory.IsTensorEquivalent ℂ C (Conjugate.Category σ) := by
  rw [N.tensor_standard_iff,N.tensor_yangLee_iff σ h]
  exact N.globalDim_cases

variable [BraidedCategory C] [BraidedCategory D] (r : RibbonStructure C) (s : RibbonStructure D)

/-- Recognition after changing the scalar action of a fixed category. -/
theorem conjugate_ribbon_iff (φ : ℂ ≃+* ℂ) :
    r.EquivalentAfterConjugation s φ ↔
      twistScalar ℂ r (N.label 1) = φ (twistScalar ℂ s (M.label 1)) := by
  let V := M.label
  have m := (conjugate_categoryTable φ V).trans M.table
  have e := conjugate_twistScalar s φ (M.label 1)
  let := FusionCategory.conjugate (C := D) φ
  let P : Numbering D := .ofTable V m
  exact (N.ribbon_iff P r s).trans ⟨fun h => h.trans e, fun h => h.trans (Eq.symm e)⟩

theorem ribbon_conjugate_iff :
    TensorCategory.IsRibbonEquivalent ℂ r.θ (Conjugate.ribbon σ).θ ↔
      twistScalar ℂ r (N.label 1) = σ (twist tau : ℂ) := by
  let := FusionCategory.ofExisting ℂ (Conjugate.Category σ)
  rw [N.ribbon_iff (Conjugate.numbering σ),Conjugate.generator_twist]

include N in
/-- Recognition by concrete conjugated F-, R- and twist symbols.
The obtained equivalence preserves every twist component. -/
theorem ribbon_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, let ρ := σ.toRingEquiv.toRingHom
      letI := Conjugate.rigid ρ
      TensorCategory.IsRibbonEquivalent ℂ r.θ (Conjugate.ribbon ρ).θ := by
  obtain ⟨σ,h,_⟩ := exists_parameter (N.primitive r)
  let ρ := σ.toRingEquiv.toRingHom
  let := Conjugate.rigid ρ
  exact ⟨σ,(N.ribbon_conjugate_iff ρ r).mpr h.symm⟩

include N in
/-- Every braiding on the Fibonacci rule is modular for its unique ribbon. -/
theorem modular : r.IsModular ℂ := by
  obtain ⟨σ,H⟩ := N.ribbon_model r
  let ρ := σ.toRingEquiv.toRingHom
  let := Conjugate.rigid ρ
  change TensorCategory.IsRibbonEquivalent ℂ r.θ (Conjugate.ribbon ρ).θ at H
  obtain ⟨_,_,F,b,h,g,t⟩ := H
  let := h.additive
  let := h.linear
  exact (TensorCategory.isModular_iff_of_preservesTwist ℂ F t).mpr (Conjugate.modular ρ)

/-- The intrinsic dimension is recovered directly from the nonunit twist. -/
theorem globalDim_of_twist :
    TensorCategory.globalDim ℂ C =
      2 - (twistScalar ℂ r (N.label 1) + (twistScalar ℂ r (N.label 1))⁻¹) := by
  obtain ⟨σ,h,d⟩ := exists_parameter (N.primitive r)
  let ρ := σ.toRingEquiv.toRingHom
  let := Conjugate.rigid ρ
  let := FusionCategory.ofExisting ℂ (Conjugate.Category ρ)
  have a := (N.ribbon_iff_braided r (Conjugate.ribbon ρ)).mp ((N.ribbon_conjugate_iff ρ r).mpr h.symm)
  rw [a.isTensorEquivalent.globalDim_eq,Conjugate.globalDim,sub_eq_add_neg]
  exact congrArg (2 + ·) d

private theorem sum_inv_eq {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x = y⁻¹ := by
  constructor
  · intro h
    have q : (x-y)*(x-y⁻¹) = 0 := by
      calc
        _ = x * ((x+x⁻¹) - (y+y⁻¹)) := by field_simp; ring
        _ = 0 := by rw [h,sub_self,mul_zero]
    exact (mul_eq_zero.mp q).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl|rfl)
    · rfl
    · rw [inv_inv,add_comm]

theorem tensor_iff_twist :
    TensorCategory.IsTensorEquivalent ℂ C D ↔
      twistScalar ℂ r (N.label 1) = twistScalar ℂ s (M.label 1) ∨
      twistScalar ℂ r (N.label 1) = (twistScalar ℂ s (M.label 1))⁻¹ := by
  rw [N.tensor_iff M,N.globalDim_of_twist r,M.globalDim_of_twist s,sub_right_inj]
  exact sum_inv_eq ((N.primitive r).ne_zero (by decide)) ((M.primitive s).ne_zero (by decide))

include N M in
/-- Forgetting the braiding identifies exactly the two opposite orientations. -/
theorem tensor_iff_braided_or_reverse :
    TensorCategory.IsTensorEquivalent ℂ C D ↔
      TensorCategory.IsBraidedEquivalent ℂ C D ∨
      @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ D _ _ _ _ _ (reverseBraiding D) := by
  obtain ⟨r⟩ := N.ribbon
  obtain ⟨s⟩ := M.ribbon
  rw [N.tensor_iff_twist M r s,N.braided_iff M r s,
    @Numbering.braided_iff C D _ _ _ _ _ (reverseBraiding D) N M r s.reverse,
    reverseRibbon_twist_over ℂ s]

end Numbering
end CatLib.Fibonacci
