/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:09:51 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointRecognition
public import CatLib.Modular.HopfLinkCharacters
public import CatLib.Modular.ReverseRibbonData
public import CatLib.NumberTheory.ReciprocalPair
public import CatLib.TensorCategory.Equivalence.GlobalDimension
import Mathlib.Tactic.LinearCombination

/-! # Forgetting the braiding in the adjoint A₂ family

The intrinsic dimension determines the linear tensor category of any
braided realization. Exactly two opposite orientations have this dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

private theorem cubic_inj {x y : ℂ} (a : x ^ 3 - 2 * x ^ 2 - x + 1 = 0)
    (b : y ^ 3 - 2 * y ^ 2 - y + 1 = 0) (h : x ^ 2 = y ^ 2) : x = y := by
  have nz : x ^ 2 ≠ 1 := by
    intro eq
    have t : x * (x ^ 2 - 1) = 2 * x ^ 2 - 1 := by linear_combination a
    rw [eq] at t
    norm_num at t
  apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
  calc
    x * (x ^ 2 - 1) = 2 * x ^ 2 - 1 := by linear_combination a
    _ = y * (x ^ 2 - 1) := by rw [h]; linear_combination -b

variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D]
    {e : Fin 5 ≃ SimpleClass C} {f : Fin 5 ≃ SimpleClass D}
    (h : categoryTable ℂ e = rule) (k : categoryTable ℂ f = rule)
    (r : RibbonStructure C) (s : RibbonStructure D)
local notation "d" => ribbonSimpleDimensionOver ℂ r
local notation "t" => twistScalar ℂ r (e 3)
local notation "w" => twistScalar ℂ s (f 3)
include h

theorem global_dimension : globalDim ℂ C = 7 * d (e 3) ^ 2 :=
  pivotal_global h _ r.isSpherical

include k

theorem global_dimension_eq_iff :
    globalDim ℂ C = globalDim ℂ D ↔ t = w ∨ t = w⁻¹ := by
  rw [global_dimension h r,global_dimension k s,mul_right_inj' (by norm_num : (7:ℂ) ≠ 0),
    ← add_inv_eq_add_inv_iff ((primitive h r).ne_zero (by decide))
      ((primitive k s).ne_zero (by decide))]
  have eq : d (e 3) = ribbonSimpleDimensionOver ℂ s (f 3) ↔ t + t⁻¹ = w + w⁻¹ := by
    rw [dim h r,dim k s,add_assoc,add_assoc,add_right_inj]
  exact ⟨fun z => eq.mp (cubic_inj (dimensions h r).2.2 (dimensions k s).2.2 z),
    fun z => congrArg (· ^ 2) (eq.mpr z)⟩

theorem reversed_iff :
    @IsBraidedEquivalent ℂ _ C _ _ _ _ D _ _ _ _ _ (reverseBraiding D) ↔ t = w⁻¹ := by
  rw [← reverseRibbon_twist_over ℂ s (f 3)]
  let sr := s.reverse
  let := reverseBraiding D
  let := BraidedFusionCategory.ofExisting ℂ D
  exact braided_iff h k r sr

theorem tensor_iff : IsTensorEquivalent ℂ C D ↔ globalDim ℂ C = globalDim ℂ D := by
  refine ⟨IsTensorEquivalent.globalDim_eq,fun eq => ?_⟩
  obtain ⟨r⟩ := ribbon h
  obtain ⟨s⟩ := ribbon k
  rcases (global_dimension_eq_iff h k r s).mp eq with a | a
  · exact ((braided_iff h k r s).mpr a).isTensorEquivalent
  have b := (reversed_iff h k r s).mpr a
  let := reverseBraiding D
  exact b.isTensorEquivalent

theorem tensor_iff_twist : IsTensorEquivalent ℂ C D ↔ t = w ∨ t = w⁻¹ :=
  (tensor_iff h k).trans (global_dimension_eq_iff h k r s)

theorem tensor_iff_braided_or_reverse :
    IsTensorEquivalent ℂ C D ↔ IsBraidedEquivalent ℂ C D ∨
      @IsBraidedEquivalent ℂ _ C _ _ _ _ D _ _ _ _ _ (reverseBraiding D) := by
  obtain ⟨r⟩ := ribbon h
  obtain ⟨s⟩ := ribbon k
  rw [tensor_iff_twist h k r s,braided_iff h k r s,reversed_iff h k r s]

end CatLib.AdjointThreeFour
