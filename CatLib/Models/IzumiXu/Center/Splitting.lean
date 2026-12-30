/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:25:06 +08:00
-/
module

public import CatLib.Models.IzumiXu.Center.Pointed
public import CatLib.FusionCategory.Pointed.IntrinsicDimension
public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.MugerBraidedDecomposition

/-! # Splitting off the pointed factor of an Izumi–Xu center

The pointed sector has rank three and is nondegenerate. Multiplication
therefore realizes an actual braided Deligne product, whose complementary
factor is nondegenerate and has only the unit as an invertible object.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Double
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
  Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable (s : Branch) (σ : ℂ ≃+* ℂ)
local notation "V" => Galois.Space s σ
local notation "Z" => Center V

local instance : BraidedFusionCategory ℂ (Z) :=
  BraidedFusionCategory.ofExisting ℂ _

theorem card_units : Nat.card (Skeleton (Z))ˣ = 3 := by
  let := SimpleClass.fintype ℂ (Z)
  exact (Nat.card_congr ((pointedLabels s σ).trans (invertibleLabelsEquiv ℂ)).symm).trans
    (Nat.card_fin _)

local instance fintypeCenter : Fintype (SimpleClass (Z)) := SimpleClass.fintype ℂ _
local notation "P" => invertibles ℂ (Z)
local notation "Q" => ClosedSimpleClasses.centralizer (P)

theorem pointed_rank : Nat.card (SimpleClass (P).Category) = 3 :=
  (rank_invertibles ℂ).trans (card_units s σ)

theorem pointed_nondegenerate : IsMugerNondegenerate (P).Category := by
  apply invertibles_nondegenerate_of_self
  intro i hi ne
  refine ⟨σ omega,?_,self_nontrivial s σ i hi ne⟩
  intro e
  have h : omega ^ 2 = 1 := σ.injective (by rw [map_pow,map_one,e])
  apply omega_ne_one
  exact (show omega ^ 3 = omega by rw [show 3 = 2+1 from rfl,pow_succ,h,one_mul]).symm.trans
    Diagonal.cube

theorem complement_nondegenerate : IsMugerNondegenerate (Q).Category :=
  ((P).nondegenerate_centralizer_iff (pointed_nondegenerate s σ)).mpr
    (isMugerNondegenerate_center ℂ)

theorem complement_perfect : Subsingleton (Skeleton (Q).Category)ˣ :=
  invertibles_centralizer_perfect ℂ (pointed_nondegenerate s σ)

/-- The equivalence is induced by tensor multiplication of the two sectors. -/
def splitting :
    LinearBraidedEquivalence ℂ (FusionProduct ℂ (P).Category (Q).Category) (Z) :=
  (P).mugerBraidedEquivalence (pointed_nondegenerate s σ)

theorem rank_formula : Nat.card (SimpleClass (Z)) =
    3 * Nat.card (SimpleClass (Q).Category) := by
  rw [← card_units s σ]
  exact (pointed_factor_dimensions ℂ (pointed_nondegenerate s σ)
    (by rw [card_units]; norm_num)).1

theorem complement_intrinsicDim :
    TensorCategory.globalDim ℂ (Q).Category = TensorCategory.globalDim ℂ (V) ^ 2 / 3 := by
  have h := (pointed_factor_dimensions ℂ (pointed_nondegenerate s σ)
    (by rw [card_units]; norm_num)).2
  rw [FusionCategory.intrinsicDim_center ℂ (V),card_units] at h
  rw [h]
  push_cast
  ring

theorem complement_fpDim :
    (Q).fpDim = fusionGlobalFPDim (C := V) ℂ ^ 2 / 3 := by
  have h := (P).fpDim_mul_centralizer_of_nondegenerate (pointed_nondegenerate s σ)
  rw [fpDim_invertibles, card_units, globalFPDim_center] at h
  norm_num at h
  linarith

end CatLib.IzumiXu.Double
