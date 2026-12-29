/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:11:44 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.PointedDual

/-!
# Counting linear simple representations

The skeleton unit of a degree-one representation determines its
multiplicative character, and every complex linear character gives
a simple character line. Thus the linear simples have the cardinality
of the abelianization, without a pointedness hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000
variable (G : Type) [Group G] [Fintype G]
local notation "I" => SimpleClass (FDRep ℂ G)
set_option quotPrecheck false
local notation "L" => {i : I // Module.finrank ℂ i.rep.V = 1}
local instance : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩

private def skeletonLine (i : L) : (Skeleton (FDRep ℂ G))ˣ :=
  ((isTensorInvertible_iff_isUnit i.val.rep).mp (tensorInvertible_of_fusionFPDim_sq ℂ i.val
    (by rw [fusionFPDim_eq_finrank,i.property,Nat.cast_one,one_pow]))).unit

private theorem skeletonLine_injective : Function.Injective (skeletonLine G) := by
  intro i j eq
  have h := congrArg Units.val eq
  change toSkeleton i.val.rep = toSkeleton j.val.rep at h
  exact Subtype.ext (by simpa using SimpleClass.of_eq_iff.mpr (toSkeleton_eq_toSkeleton_iff.mp h))

private def simpleLine (χ : G →* ℂˣ) : L := by
  let f := (Units.coeHom ℂ).comp χ
  let := characterLine_simple f
  refine ⟨.of (characterLine f),?_⟩
  rw [← Nat.cast_inj (R := ℝ),← fusionFPDim_eq_finrank,
    fusionFPDim_iso ℂ (SimpleClass.repOfIso _),fusionFPDim_eq_finrank]
  rw [Nat.cast_one]
  change (Module.finrank ℂ ℂ : ℝ) = 1
  simp

private theorem simpleLine_injective : Function.Injective (simpleLine G) := by
  intro χ ψ eq
  let f := (Units.coeHom ℂ).comp χ
  let g := (Units.coeHom ℂ).comp ψ
  let := characterLine_simple f
  let := characterLine_simple g
  have h : SimpleClass.of (characterLine f) = SimpleClass.of (characterLine g) :=
    by simpa only [simpleLine,f,g] using congrArg Subtype.val eq
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
  ext x
  have v := congrFun (FDRep.char_iso e) x
  rw [characterLine_character,characterLine_character] at v
  exact v

/-- The number of simple complex lines equals the number of characters. -/
theorem simple_line_count : Nat.card (L) = Nat.card (G →* ℂˣ) := by
  let := SimpleClass.fintype ℂ (FDRep ℂ G)
  have pos : 0 < Nat.card (G →* ℂˣ) :=
    Nat.pos_of_mul_pos_right ((character_count ℂ G).trans_gt Nat.card_pos)
  let := Nat.finite_of_card_ne_zero pos.ne'
  exact le_antisymm (Nat.card_le_card_of_injective _
    ((line_injective ℂ G).comp (skeletonLine_injective G)))
    (Nat.card_le_card_of_injective _ (simpleLine_injective G))

/-- The degree-one contribution to the sum of squares. -/
theorem simple_line_count_mul_commutator :
    Nat.card (L) * Nat.card (commutator G) = Nat.card G := by
  rw [simple_line_count,character_count]

end CatLib.FiniteGroupRepresentations
