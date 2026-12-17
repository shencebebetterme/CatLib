/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:55:03 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.NormalizerHom
public import CatLib.Models.GradedVec.Twist.SubgroupCharacters
public import CatLib.TensorCategory.Module.RegularTwist
public import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Characters as the kernel of the normalizer map

Twisting the left regular action by a character realizes its invertible
bimodule. Schur's lemma for the regular right module proves injectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open Bimodule
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

local notation "U" => (Skeleton D)ˣ
local notation "F" => characterEnd H (Set.toFinite _) hω ψ hψ
local notation "R" => RightModules.regular (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))

/-- Diagonal character twists multiply pointwise under relative tensor. -/
def characterClass : (H →* kˣ) →* Skeleton D where
  toFun χ := toSkeleton (show D from regularTwist (F χ))
  map_one' := by
    rw [characterEnd_one]
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨regularTwist_id _⟩
  map_mul' χ τ := by
    rw [characterEnd_comp, ← Skeleton.toSkeleton_tensorObj]
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(regularTwist_comp _ _).symm⟩

def characterHom : (H →* kˣ) →* U := (characterClass (hω := hω) (hψ := hψ)).toHomUnits

variable [IsAlgClosed k]

theorem characterHom_injective :
    Function.Injective (characterHom (hω := hω) (hψ := hψ)) := by
  intro χ τ eq
  have e : toSkeleton (show D from regularTwist (F χ)) =
      toSkeleton (show D from regularTwist (F τ)) := congrArg Units.val eq
  obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp e
  let t : R ≅ R := rightIso i
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  obtain ⟨z,hz⟩ := endomorphism_simple_eq_smul_id k t.hom
  have nz : z ≠ 0 := by
    intro h
    rw [h,zero_smul] at hz
    exact id_nonzero R (by rw [← t.hom_inv_id, ← hz, zero_comp])
  have scalar : z • 𝟙 (Alg).X = i.hom.hom := congrArg Monad.Algebra.Hom.f hz
  have inter := i.hom.left_act_hom
  rw [regularTwist_left, regularTwist_left, ← scalar] at inter
  change ((F χ).hom ▷ (Alg).X ≫ MonObj.mul) ≫ (z • 𝟙 (Alg).X) =
    (Alg).X ◁ (z • 𝟙 (Alg).X) ≫ (F τ).hom ▷ (Alg).X ≫ MonObj.mul at inter
  rw [MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, whiskerLeft_id, Category.id_comp] at inter
  apply (characterEnd_bijective H (Set.toFinite _) hω ψ hψ).injective
  apply Mon.Hom.ext
  exact regular_action_injective (A := Alg) (smul_right_injective _ nz inter)

variable [CharZero k]

theorem character_range_eq_ker :
    (characterHom (hω := hω) (hψ := hψ)).range =
      (normalizerHom (hω := hω) (hψ := hψ)).ker := by
  ext u
  rw [mem_kernel_iff]
  constructor
  · rintro ⟨χ,rfl⟩
    let P : D := regularTwist (F χ)
    have e : toSkeleton P = toSkeleton (carrier (characterHom (hω := hω) (hψ := hψ) χ)) :=
      (toSkeleton_fromSkeleton_obj _).symm
    obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp e
    have h : HasDegree P 1 := (hasDegree_unit (hω := hω) (hψ := hψ) 1).mpr H.one_mem
    exact h.of_retract (.ofIso i)
  · intro hu
    obtain ⟨i⟩ := hu.right_iso (carrier_invertible u)
    let j : Bimodule.right (carrier u) ≅ R := i.symm ≪≫
      (rightModuleMonad (Alg).X).free.mapIso (TwistedGradedVec.lineUnitIso ω hω) ≪≫
        RightModules.freeUnitIsoRegular (Alg).X
    obtain ⟨f,⟨e⟩⟩ := exists_regularTwist (carrier u) j
    obtain ⟨χ,rfl⟩ := (characterEnd_bijective H (Set.toFinite _) hω ψ hψ).surjective f
    exact ⟨χ,Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨e.symm⟩).trans
      (toSkeleton_fromSkeleton_obj _))⟩

/-- The intrinsic extension of the realized normalizer subgroup by the character group. -/
def invertibleExtension : GroupExtension (H →* kˣ) U (normalizerHom (hω := hω) (hψ := hψ)).range where
  inl := characterHom
  rightHom := normalizerHom.rangeRestrict
  inl_injective := characterHom_injective
  rightHom_surjective := MonoidHom.rangeRestrict_surjective _
  range_inl_eq_ker_rightHom := by rw [MonoidHom.ker_rangeRestrict,character_range_eq_ker]

end CatLib.GroupTheoreticalCategory
