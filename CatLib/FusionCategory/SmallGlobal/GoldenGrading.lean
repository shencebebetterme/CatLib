/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:43:12 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.GoldenEntry
public import CatLib.FusionCategory.Grading.DimensionIndex

/-! # Finding golden dimensions without a simple-field hypothesis -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))

local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
open QuadraticCharacter
local notation "R" => Real.sqrt 5
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

open scoped goldenRatio
attribute [local instance] ClosedSimpleClasses.fusionCategory

/-- If the simple dimensions generate a larger field, the Galois grading
puts the neutral component in the smaller trace range. -/
theorem golden_of_trace (τ : ℂ ≃+* ℂ) (move : τ F ≠ F)
    (coord : ∀ x : ℂ, x ∈ K → IsIntegral ℤ x → Nonempty (IntegerCoordinates 5 x (τ x)))
    {n : ℤ} (mass : (n:ℂ) = F + τ F) (sm : (n:ℝ) - D < 4)
    (rank : n ≤ 15 ∨ n ≤ 30 ∧ 6 ≤ Fintype.card L) :
    ∃ i : L, fusionFPDim ℂ i.rep = φ := by
  rcases dimension_index (C := C) ℂ with all|⟨m,hm,eq⟩
  · exact golden_entry τ move (fun i => coord _ (all i) (perron_int i)) mass sm rank
  let S := dimensionSubcategory (C := C) ℂ K
  let := SimpleClass.fintype ℂ S.Category
  have ne : τ (S.fpDim:ℂ) ≠ (S.fpDim:ℂ) := by
    intro h
    apply move
    have val : D = m * S.fpDim := eq
    rw [val,Complex.ofReal_mul,Complex.ofReal_natCast,map_mul,map_natCast,h]
  obtain ⟨c⟩ := coord _ S.fpDim_mem_globalFPField (of_perron (C := S.Category)).dn.choose
  have total : n = m*c.trace := by
    have val : D = m * S.fpDim := eq
    apply Int.cast_injective (α := ℂ)
    rw [mass,val,Complex.ofReal_mul,Complex.ofReal_natCast,map_mul,map_natCast,
      Int.cast_mul,Int.cast_natCast,c.sum,mul_add]
  have small : c.trace ≤ 15 := by
    by_contra! h
    have lo : 2 ≤ (m:ℤ) := by omega
    have : n ≤ 30 := by omega
    nlinarith
  have short : (c.trace:ℝ)-S.fpDim < 4 := by
    have val : D = m * S.fpDim := eq
    have h : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [val,total,Int.cast_mul,Int.cast_natCast] at sm
    by_contra! hn
    nlinarith
  have terms (i : SimpleClass S.Category) : (fusionFPDim ℂ i.rep:ℂ) ∈ K := by
    rw [S.fpDim_obj]
    exact (dimensionSubcategory_iff ℂ K i.rep.obj).mp i.rep.property
  obtain ⟨i,h⟩ := golden_entry (C := S.Category) τ ne (fun i => coord _ (terms i) (perron_int i))
    c.sum short (.inl small)
  rw [S.fpDim_obj,← fusionFPDim_iso ℂ (S.underlyingRepIso i)] at h
  exact ⟨_,h⟩

end CatLib.SmallGlobal
