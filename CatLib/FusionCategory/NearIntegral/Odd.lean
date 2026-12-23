/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:42:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Odd.Perron
public import CatLib.FusionCategory.Finiteness.GrothendieckMaps
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.FusionCategory.NearIntegral.PointedCommutativity
public import CatLib.FusionCategory.NearIntegral.Spherical

/-! # Near-integral categories with an odd-dimensional complement -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)

variable {S : ClosedSimpleClasses ℂ C} (mem : ∀ i, S.mem i ↔ i ≠ ρ)
include mem

theorem complement_size : S.fpDim = (N).toNat ∧
    Nat.card (SimpleClass S.Category) + 1 = Nat.card I := by
  have e : univ.filter S.mem = univ.erase ρ := by ext; simp [mem]
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  constructor
  · rw [S.fpDim_eq_sum,e,← Int.cast_natCast,Int.toNat_of_nonneg h.mass_positive.le,
      Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [h.fusion_natural (mem_erase.mp hi).1,Int.cast_pow,Int.cast_natCast]
  · rw [Nat.card_congr S.simpleEquiv,Nat.card_eq_fintype_card,Fintype.card_subtype,e,
      Nat.card_eq_fintype_card,card_erase_add_one (mem_univ _),card_univ]

theorem commutative_of_complement (comm : IsMulCommutative (GrothendieckRing S.Category)) :
    IsMulCommutative (GrothendieckRing C) := by
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  refine ⟨⟨fun a b => ?_⟩⟩
  have e (i : I) : LinearMap.mulLeft ℤ (of i.rep) = LinearMap.mulRight ℤ (of i.rep) := by
    apply (simpleBasis ℂ).ext
    intro j
    rw [simpleBasis_apply]
    by_cases hi : i = ρ
    · rw [hi]; exact h.exceptional_commutes j
    by_cases hj : j = ρ
    · rw [hj]; exact (h.exceptional_commutes i).symm
    let X : S.Category := ⟨i.rep,(S.simple_rep i).mpr ((mem i).mpr hi)⟩
    let Y : S.Category := ⟨j.rep,(S.simple_rep j).mpr ((mem j).mpr hj)⟩
    have eq := congrArg (fusionMap ℂ S.property.ι) (comm.is_comm.comm (of X) (of Y))
    rw [map_mul,map_mul,fusionMap_of,fusionMap_of] at eq
    exact eq
  have f : LinearMap.mulLeft ℤ b = LinearMap.mulRight ℤ b := by
    apply (simpleBasis ℂ).ext
    intro i
    rw [simpleBasis_apply]
    exact (LinearMap.congr_fun (e i) b).symm
  exact (LinearMap.congr_fun f a).symm

omit mem
include h

theorem odd_rank (odd : Odd N) : ∃ q : ℕ, (N).toNat + 1 = Nat.card I + 16*q := by
  have o : Odd (N).toNat := by
    rw [← Int.odd_coe_nat,Int.toNat_of_nonneg h.mass_positive.le]
    exact odd
  obtain ⟨S,mem⟩ := h
  obtain ⟨dim,r⟩ := complement_size mem
  obtain ⟨q,e⟩ := OddDimension.rank (C:=S.Category) o dim
  exact ⟨q,by omega⟩

/-- No irrationality hypothesis is needed in this range. -/
theorem commutative_of_odd (odd : Odd N) (small : Nat.card I ≤ 13) :
    IsMulCommutative (GrothendieckRing C) := by
  have o : Odd (N).toNat := by
    rw [← Int.odd_coe_nat,Int.toNat_of_nonneg h.mass_positive.le]
    exact odd
  obtain ⟨S,mem⟩ := h
  obtain ⟨dim,r⟩ := complement_size mem
  exact commutative_of_complement mem (OddDimension.commutative o dim (by omega))

end CatLib.IsNearIntegralAt
