/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:57:30 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.PrimePairGroup
public import CatLib.FusionCategory.Center.GrassmannianMorita
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # The three-letter case and the reduction for at least five letters -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory FusionCenter SubgroupDatum
open scoped IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  {α : Type} [Fintype α] [DecidableEq α]

/-- Nikshych–Riepel, equation (34). -/
theorem three_letters (h : Nat.card α = 3) :
    Nonempty (BraidedAutEquivClass k (Center (Untwisted k (Equiv.Perm α))) ≃*
      Multiplicative (ZMod 2)) := by
  have size : Nat.card (Equiv.Perm α) = 2*3 := by rw [Nat.card_perm,h]; rfl
  have ne : ¬ IsMulCommutative (Equiv.Perm α) := by
    rw [Equiv.Perm.isMulCommutative_iff_card_le_two,h]; decide
  obtain ⟨f⟩ := PrimeProduct.dihedral k (by decide : 2 < 3) size ne
  have t : Nat.card (DihedralGroup ((3-1)/2)) = 2 := DihedralGroup.nat_card
  have := isCyclic_of_prime_card t
  exact ⟨f.symm.trans (mulEquivOfCyclicCardEq (t.trans (Nat.card_zmod 2).symm))⟩

theorem alternating_no_abelian (h : 5 ≤ Nat.card α) (H : Subgroup (alternatingGroup α))
    (n : H.Normal) (c : IsMulCommutative H) : H = ⊥ := by
  have := alternatingGroup.isSimpleGroup h
  refine n.eq_bot_or_eq_top.resolve_right fun t => ?_
  subst H
  have ab : IsMulCommutative (alternatingGroup α) := by
    refine ⟨⟨fun a b => ?_⟩⟩
    exact congrArg Subtype.val (mul_comm (⟨a,Subgroup.mem_top a⟩ : (⊤ : Subgroup (alternatingGroup α)))
      ⟨b,Subgroup.mem_top b⟩)
  have := alternatingGroup.isMulCommutative_iff_card_le_three.mp ab
  omega

theorem symmetric_no_abelian (h : 5 ≤ Nat.card α) (H : Subgroup (Equiv.Perm α))
    (n : H.Normal) (c : IsMulCommutative H) : H = ⊥ := by
  by_contra ne
  have l := Equiv.Perm.alternatingGroup_le_of_normal h (H.nontrivial_iff_ne_bot.mpr ne)
  have ab : IsMulCommutative (alternatingGroup α) := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subgroup.inclusion_injective l
    rw [map_mul,map_mul,mul_comm]
  have := alternatingGroup.isMulCommutative_iff_card_le_three.mp ab
  omega

/-- Remark 8.2 for the alternating group. -/
def alternating (h : 5 ≤ Nat.card α) :
    BraidedAutEquivClass k (Center (Untwisted k (alternatingGroup α))) ≃*
      StabilizerParameters (𝕜 := k) (alternatingGroup α) :=
  centerAutEquiv (alternating_no_abelian h)

/-- Remark 8.2 for the symmetric group. -/
def symmetric (h : 5 ≤ Nat.card α) :
    BraidedAutEquivClass k (Center (Untwisted k (Equiv.Perm α))) ≃*
      StabilizerParameters (𝕜 := k) (Equiv.Perm α) :=
  centerAutEquiv (symmetric_no_abelian h)

end CatLib.TwistedGradedVec