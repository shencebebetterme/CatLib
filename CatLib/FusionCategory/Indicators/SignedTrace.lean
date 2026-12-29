/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:42:54 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SignedFourier
public import CatLib.FusionCategory.Center.TranslatedCharacters
public import CatLib.FusionCategory.Sphericalization.SignedInduction

/-! # The constant indicator coefficient in the signed quotient

The sum of all signed differences is fixed by inversion, by the unit
coefficient of the signed induction class. We project the dimension
orbit off this invariant vector as in Palcoux, *Grothendieck rings of
rank 5*, Lemma 5.3. No rank or degree restriction is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution CongruenceProjection IntermediateField
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "H" => (R →+* ℂ)
local notation "Q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "hs" => coverPivotal_spherical C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "e" => signedDimensionCharacter C
local notation "E" => f (e)
variable [Fintype (SimpleClass (Cover C))]

set_option synthInstance.maxSize 4096
local notation "L" => SimpleClass (Center (Cover C))
local notation "G'" => (dimensionField (Cover C) ≃ₐ[ℚ] dimensionField (Cover C))
local notation "r" => ribbonCenterOfSpherical ℂ (P) (hs)
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS (P) (r)
local notation "Z" => negativeCentralInvolution C
local notation "J" => tensorSimplePerm (centralSign C) (centralSign_square C)
local notation "X" => pivotalLabels (P) (hs)
local notation "A" => characterLabel (P) (hs)

/-- Labels of all the characters of the signed quotient. -/
def signedLabels : H ↪ L :=
  Function.Embedding.trans (⟨fun χ : H => χ.comp Q, signed_pullback_injective C⟩) A

local notation "Y" => signedLabels C

omit [Fintype (SimpleClass (Cover C))] in
theorem signedLabel_negative (χ : H) : (χ.comp Q) (signClass C) = -1 := by
  rw [RingHom.comp_apply, quotientMap_add_one, map_neg, map_one]

theorem signedLabel_member (g : G') : ∃ χ : H, X g = Y χ := by
  let b := (dimensionFieldLift (D) g).toRingHom
  refine ⟨b.comp (e), ?_⟩
  change A (b.comp (pivotalCharacter (P))) = A ((b.comp (e)).comp Q)
  rw [← signedDimensionCharacter_pullback]
  rfl

section
variable [IsFusionCategory ℂ (Center (Cover C))]
    [Fintype (SimpleClass (Center (Cover C)))]

theorem signedLabel_twist (χ : H) : T (Y χ) = 1 ∧ T (J (Y χ)) = -1 :=
  ⟨(characterLabel_spec (P) (hs) (χ.comp Q)).1,
    ((Z).translated_twist (hs) (χ.comp Q)).trans (signedLabel_negative C χ)⟩

theorem signedLabel_sep (χ ψ : H) : Y χ ≠ J (Y ψ) := by
  intro eq
  have a := (signedLabel_twist C χ).1
  rw [eq, (signedLabel_twist C ψ).2] at a
  norm_num at a

theorem signedLabel_paired (χ ψ : H) :
    pairedEntry J S (Y χ) (Y ψ) =
      2 * (χ (signedInduction C (ψ.comp Q)) / f χ) := by
  have h := (Z).paired_character_entry (hs) (χ.comp Q) (ψ.comp Q)
    (signedLabel_negative C χ) (signedLabel_negative C ψ)
  refine h.trans ?_
  rw [(characterLabel_spec (P) (hs) (χ.comp Q)).2.2, signedQuotientCodegree_pullback]
  change 4 * (χ (signedInduction C (ψ.comp Q)) / (2 * f χ)) = _
  rw [← div_div, div_right_comm]
  ring

theorem pivotal_paired_first (g h : G') :
    pairedEntry J S (X g) (X h) = 2 * (2 * ((g*h) (pivotalReciprocal (P) (hs)):ℂ)) := by
  have neg (a : G') : pivotalOrbit (P) (hs) a (signClass C) = -1 := by
    rw [signClass, pivotalOrbit_apply, signObject_dimension, map_neg, map_one]
  refine ((Z).paired_character_entry (hs) (pivotalOrbit (P) (hs) g)
    (pivotalOrbit (P) (hs) h) (neg g) (neg h)).trans ?_
  change 4 * S (X g) (X h) = _
  rw [pivotalLabels_first]
  ring

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
  (full : Fintype.card (signedGrothendieckRing C →+* ℂ) = Fintype.card (SimpleClass C))

include full in
theorem signedLabel_rows (ψ : H) :
    ∑ χ : H, pairedEntry J S (Y χ) (Y ψ) = 2 := by
  simp only [signedLabel_paired, ← Finset.mul_sum, signed_unit_column C full,
    signedInduction_unit, Int.cast_one, mul_one]

end

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
    [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]

/-- Constant coefficient bound on every complete signed character table. -/
theorem signed_trace_bounds
    (full : Fintype.card (signedGrothendieckRing C →+* ℂ) = Fintype.card (SimpleClass C)) :
    let k : ℝ := Module.finrank ℚ K
    let n : ℝ := Fintype.card I
    (∑ g : G, (g (signedIndicatorWeight C) : ℂ).re) ≤ 1 ∧
      2 * |(∑ g : G, (g (signedReciprocal C) : ℂ).re) - k/n| + 2 * (k/n) - 1 ≤
        ∑ g : G, (g (signedIndicatorWeight C) : ℂ).re := by
  let := fusionCategory_center ℂ (D)
  let : Finite L := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite L
  let : NeZero (ribbonTwistLevel (r)) := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices (P) (hs) (r) (centerBraidingTwist_induced (P))
  obtain ⟨π, surj, -, hπ⟩ := exists_pivotal_quotient (P) (hs) M
  let j := (coverGalois C).toEquiv
  let := Fintype.ofEquiv G j
  have period (χ : H) : (T (Y χ))⁻¹^2 = 1 ∧ (T (J (Y χ)))⁻¹^2 = 1 := by
    obtain ⟨a,b⟩ := signedLabel_twist C χ
    norm_num [a,b]
  have bound := M.paired_constant J Y (signedLabel_sep C) X π
    (signedLabel_member C) period
    (fun a g => ⟨pivotalLabels_move (P) (hs) M π hπ a g, (Z).translated_move (hs) M π hπ a g⟩)
    (signedLabel_rows C full)
    (fun g => 2 * (g (pivotalReciprocal (P) (hs)):ℂ))
    (fun g => (g (pivotalIndicator (P) (hs)):ℂ))
    (pivotal_paired_first C) ((Z).paired_second_entry (hs) M π hπ surj)
  have card : Fintype.card G' = Module.finrank ℚ K :=
    (Fintype.card_congr j.symm).trans (dimensionField_card C)
  have recSum : (∑ g : G', (2 * (g (pivotalReciprocal (P) (hs)):ℂ)).re) =
      ∑ g : G, (g (signedReciprocal C) : ℂ).re := by
    rw [← Equiv.sum_comp j]
    refine Finset.sum_congr rfl fun g _ => congrArg Complex.re ?_
    change 2 * (coverGalois C g (pivotalReciprocal (P) (hs)):ℂ) = _
    rw [coverGalois_reciprocal]
    ring
  have indSum : (∑ g : G', (g (pivotalIndicator (P) (hs)):ℂ).re) =
      ∑ g : G, (g (signedIndicatorWeight C):ℂ).re := by
    rw [← Equiv.sum_comp j]
    exact Finset.sum_congr rfl fun g _ => congrArg Complex.re (coverGalois_indicator C g)
  simpa only [card, full, recSum, indSum] using bound

end CatLib.IntrinsicSphericalization
