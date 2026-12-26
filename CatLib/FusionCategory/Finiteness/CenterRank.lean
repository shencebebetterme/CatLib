/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:30:22 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidedDimensionSquare
public import CatLib.FusionCategory.Finiteness.CentralizerRank
public import CatLib.FusionCategory.Finiteness.IntegralRank
public import CatLib.FusionCategory.Symmetric.Integrality

/-! # Rank of the Drinfeld center of a braided spherical fusion category

The positive and negative sections are mutual centralizers. Their intersection
is symmetric, so its dimension is bounded in terms of its rank by the integral
case. This implements the center step of quantum-topology R226 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimpleClasses
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
  (A : ClosedSimpleClasses k C)

/-- A subcategory and its centralizer together give a rank estimate for the
ambient modular category, with the square of the intersection dimension. -/
theorem rank_le_mul_centralizer_mul_sq (r : RibbonStructure C) (hm : r.IsModular k) :
    (Fintype.card (SimpleClass C) : ℝ) ≤ Fintype.card A.Label *
      (Fintype.card A.centralizer.Label : ℝ) * (A ⊓ A.centralizer).fpDim ^ 2 := by
  have h := (A ⊓ A.centralizer).rank_le_centralizer_mul_fpDim r hm
  rw [← A.sup_centralizer_eq_centralizer_inf] at h
  rw [sq, ← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (A.rank_sup_le A.centralizer) (fpDim_pos _).le)

end ClosedSimpleClasses

/-- An upper bound on the rank of the Drinfeld center in the braided
spherical case. -/
def braidedCenterRankBound (n : ℕ) : ℕ := n * n * weaklyIntegralDimensionBound n ^ 2

namespace ClosedSimpleClasses
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] (A : ClosedSimpleClasses ℂ C)

/-- Symmetric subcategories have the same uniform dimension bound as all
weakly integral fusion categories of the given rank. -/
theorem fpDim_le_of_symmetric {n : ℕ} (sym : A ≤ A.centralizer) (hr : Fintype.card A.Label ≤ n) :
    A.fpDim ≤ weaklyIntegralDimensionBound n := by
  let := A.fusionCategory
  let := A.symmetricCategoryOfLE sym
  apply weaklyIntegral_globalFPDim_le_of_rank_le
    (IsIntegralFusion.isWeaklyIntegral ℂ (integral_of_symmetric (C := A.Category)))
  rw [Nat.card_congr A.simpleEquiv, Nat.card_eq_fintype_card]
  exact hr

/-- Bound the rank of a modular category by a common bound on the ranks
of a pair of mutual centralizers. -/
theorem rank_le_of_centralizer_pair (r : RibbonStructure C) (hm : r.IsModular ℂ)
    {n : ℕ} (ha : Fintype.card A.Label ≤ n) (hb : Fintype.card A.centralizer.Label ≤ n) :
    Fintype.card (SimpleClass C) ≤ braidedCenterRankBound n := by
  let K := A ⊓ A.centralizer
  have sym : K ≤ K.centralizer :=
    (inf_le_right : K ≤ A.centralizer).trans (centralizer_antitone inf_le_left)
  have hk : Fintype.card K.Label ≤ n := by
    let f (i : K.Label) : A.Label := ⟨i.val,i.property.1⟩
    exact (Fintype.card_le_of_injective f
      (fun i j h => Subtype.ext (congrArg (fun a : A.Label => a.val) h))).trans ha
  have bound := K.fpDim_le_of_symmetric sym hk
  have e : (Fintype.card (SimpleClass C) : ℝ) ≤
      (n : ℝ) * n * (weaklyIntegralDimensionBound n : ℝ) ^ 2 := by
    refine (A.rank_le_mul_centralizer_mul_sq r hm).trans ?_
    exact mul_le_mul (by exact_mod_cast Nat.mul_le_mul ha hb)
      (pow_le_pow_left₀ K.fpDim_pos.le bound 2) (sq_nonneg _) (by positivity)
  unfold braidedCenterRankBound
  exact_mod_cast e

end ClosedSimpleClasses

namespace FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts fusionCategory_center FusionCategory.center
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
local instance centerRankBraided : BraidedFusionCategory ℂ (Center C) := BraidedFusionCategory.ofExisting ℂ (Center C)

set_option maxHeartbeats 800000 in
/-- Only a spherical pivot on C is needed. No compatibility with the chosen
braiding is required. -/
theorem rank_center_le_of_braided_spherical (p : PivotalStructure C) (hs : p.IsSpherical)
    {n : ℕ} (hr : Nat.card (SimpleClass C) ≤ n) :
    Nat.card (SimpleClass (Center C)) ≤ braidedCenterRankBound n := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let T := (⊤ : ClosedSimpleClasses ℂ C)
  have ht : Fintype.card T.Label ≤ n := by
    rw [Nat.card_eq_fintype_card] at hr
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hr
  obtain ⟨a,-⟩ := positiveImage_labels T
  obtain ⟨b,-⟩ := negativeClasses_labels (k := ℂ) (C := C)
  rw [Nat.card_eq_fintype_card]
  apply (positiveImage T).rank_le_of_centralizer_pair (ribbonCenterOfSpherical ℂ p hs)
    (centerRibbon_isModular p hs)
  · exact (Fintype.card_congr a).symm.le.trans ht
  · rw [centralizer_positiveImage_top]
    exact (Fintype.card_congr b).symm.le.trans ht

end FusionCenter
end CatLib
