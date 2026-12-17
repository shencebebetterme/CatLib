/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:15:51 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.FusionCategory.Pointed.NormalizerMultiplier
public import CatLib.FusionCategory.Pointed.InvertibleExtension
public import CatLib.FusionCategory.Center.EquivalentDimensions
public import CatLib.Models.GradedVec.Twist.Dimension
public import CatLib.GroupTheory.CharacterCount

/-! # Naidu's pointed dual criterion -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra Subgroup
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
variable [IsAlgClosed k] [CharZero k]
local notation "U" => (Skeleton D)ˣ
local notation "N" => normalizer (H : Set G)
local notation "B" => normalizerHom (hω := hω) (hψ := hψ)
local notation "π" => QuotientGroup.mk' (H.subgroupOf (normalizer H))

/-- Count the invertible simple classes via the normalizer extension. -/
theorem card_units :
    Nat.card (U) = Nat.card (B).range * Nat.card (H →* kˣ) := by
  have r := (B).ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (B)).toEquiv] at r
  have t := (MonoidHom.ofInjective (characterHom_injective (hω := hω) (hψ := hψ))).toEquiv
  exact r.trans (congrArg (Nat.card (B).range * ·)
    (by rw [← character_range_eq_ker]; exact (Nat.card_congr t).symm))

/-- The three obstructions to pointedness contribute multiplicatively. -/
theorem card_units_mul_indices :
    Nat.card (U) * (Nat.card (commutator H) * (N).index * (B).range.index) = Nat.card G := by
  have hs : Nat.card (H.subgroupOf (N)) = Nat.card H :=
    Nat.card_congr (subgroupOfEquivOfLe (show H ≤ (N) from le_normalizer)).toEquiv
  rw [card_units,← (N).index_mul_card,
    (H.subgroupOf (N)).card_eq_card_quotient_mul_card_subgroup,hs,
    ← (B).range.index_mul_card,← character_count k H]
  ac_rfl

/-- The Morita partner has the same FP dimension as the twisted graded category. -/
theorem globalFPDim : fusionGlobalFPDim (C := D) k = (Nat.card G : ℝ) := by
  let := Fintype.ofFinite G
  let E := centerEquivalence hω H ψ hψ
  rw [FusionCenter.globalFPDim_of_center_equivalence k E.equiv,
    TwistedGradedVec.globalFPDim hω,Nat.card_eq_fintype_card]

/-- Naidu 3.4. The realized normalizer map tests the translated multiplier obstruction. -/
theorem pointed_iff :
    IsPointedTensorCategory (C := D) ↔
      IsMulCommutative H ∧ H.Normal ∧ (B).range = ⊤ := by
  rw [pointed_iff_card_units k,globalFPDim,Nat.cast_inj]
  have e := card_units_mul_indices (hω := hω) (hψ := hψ)
  have nz : Nat.card (U) ≠ 0 := by
    intro z
    rw [z,zero_mul] at e
    exact Nat.card_pos.ne' e.symm
  rw [← e]
  have one (a b : ℕ) : a*b = 1 ↔ a = 1 ∧ b = 1 := by
    refine ⟨fun p => ⟨Nat.eq_one_of_dvd_one ⟨b,p.symm⟩,
      Nat.eq_one_of_dvd_one ⟨a,p.symm.trans (mul_comm a b)⟩⟩,?_⟩
    rintro ⟨rfl,rfl⟩
    rfl
  rw [eq_comm, mul_eq_left₀ nz, one, one, Subgroup.card_eq_one,
    commutator_eq_bot_iff, Subgroup.index_eq_one, Subgroup.index_eq_one, normalizer_eq_top_iff,
    and_assoc]

end CatLib.GroupTheoreticalCategory
