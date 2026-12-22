/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:57:52 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Six
public import CatLib.FusionCategory.NearIntegral.Integral
public import CatLib.FusionCategory.Grading.TwoPrimeNonintegral
public import CatLib.FusionCategory.Symmetric.OddDimension
public import CatLib.FusionCategory.Dimension.IntegralSubcategory

/-! # Integrality in braided dimension twice an odd prime -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))

/-- With a braiding, the odd prime neutral component of a nontrivial
binary dimension grading would be Tannakian and hence transparent. -/
theorem integral_twice_prime {q : ℕ} (prime : q.Prime) (large : 2 < q)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((2*q : ℕ) : ℝ)) :
    IsIntegralFusion (C := C) ℂ := by
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := ⟨(2*q : ℕ),by exact_mod_cast dim⟩
  intro X
  apply (integralClasses_iff ℂ X).mp
  intro i _
  by_contra ni
  change ¬ ∃ z : ℤ, fusionFPDim ℂ i.rep = z at ni
  push Not at ni
  obtain ⟨_,_,γ,_,eq,_,unique⟩ :=
    FusionGrading.nonintegral_two_prime Nat.prime_two prime large dim i ni
  let S := γ.neutralClasses
  have mem (j : L) : S.mem j ↔ j ≠ i := by
    change γ.degree j = 1 ↔ _
    exact (not_iff_not.mp (by simpa using unique j))
  have h : IsNearIntegralAt ℂ i := ⟨S,mem⟩
  let := S.fusionCategory
  let := IsNearIntegralAt.inheritedSymmetry S (h.symmetric_complement S mem)
  have tan := isTannakian_of_odd_fpDim (C := S.Category) eq (prime.odd_of_ne_two (by omega))
  have central := (h.complement_tannakian_iff S mem).mp tan
  obtain ⟨n,hx⟩ := h.integral_of_central (fun j hj => central ((mem j).mpr hj)) weak i.rep
  exact ni n hx

include hs
theorem weak_eq (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    F = ∑ i, d i ^ 2 := by
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C)),Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((fusionFPDim ℂ i.rep ^ 2 : ℝ):ℂ) = _
  rw [← norm_pivotalDimension_eq_of_weaklyIntegral P hs hw, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,sphericalDimension_real P hs,sq]

theorem integral_six (dim : (∑ i, d i ^ 2) = (6:ℂ)) : IsIntegralFusion (C := C) ℂ := by
  apply integral_twice_prime (by decide : Nat.Prime 3) (by decide)
  apply Complex.ofReal_injective
  rw [weak_eq P hs (six P hs dim),dim]
  norm_num

end CatLib.SmallGlobal
