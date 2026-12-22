/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:34:38 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenMoments

/-! # Rank at least six at spherical dimension ten outside weak integrality -/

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

include hs in
theorem ten_rank (dim : (∑ i, d i ^ 2) = (10:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    6 ≤ Fintype.card (SimpleClass C) := by
  obtain ⟨eq,τ,move,coord⟩ := ten_radical P hs dim nw
  have diff : place P (AlgEquiv.refl) ≠ place P τ.toRatAlgEquiv := fun h =>
    move (DFunLike.congr_fun h.symm (⟨_,eq ▸ mem_adjoin_simple_self ℚ F⟩ : field P))
  have orth : ∑ i, d i * τ (d i) = 0 := places_orthogonal P hs _ _ diff
  have dim' : ∑ i, τ (d i)^2 = 10 := by simpa [map_ofNat] using congrArg τ dim
  let c (i : L) := (coord _ (eq.symm ▸ mem P i : d i ∈ K) (pivotalDimension_isIntegral ℂ P i.rep)).some
  obtain ⟨a,b⟩ := golden_moments d (fun i => τ (d i)) c orth (n := 20) (by rw [dim,dim'];norm_num)
  have zero (i : L) : (c i).coeff = 0 ↔ d i = τ (d i) := by
    rw [← sub_eq_zero (a := d i),(c i).difference,mul_eq_zero,Int.cast_eq_zero]
    norm_num
  let u := fusionUnitClass (C := C) ℂ
  have one : d u = 1 := (congrArg _ (pivotalDimension_iso P (fusionUnitClassRepIso ℂ))).trans
    (pivotalDimension_unit P)
  refine golden_rank (fun i => (c i).trace) (fun i => (c i).coeff) u ?_
    ((zero _).mpr (by rw [one,map_one])) a (by omega) (fun i => ?_) ?_
  · apply Int.cast_injective (α := ℂ)
    rw [(c u).sum,one,map_one]
    norm_num
  · have := (c i).parity
    norm_num at this
    omega
  intro i hi
  by_contra! single
  obtain ⟨p,nz,z⟩ := places_positive P hs dim nw
  have w : ∑ j, d j * p j = 0 := z AlgEquiv.refl
  have w' : ∑ j, τ (d j) * p j = 0 := z τ.toRatAlgEquiv
  have h := congrArg₂ (· - ·) w w'
  rw [← Finset.sum_sub_distrib,sub_self,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ ne => by rw [← (zero j).mp (single j ne),sub_self]),← sub_mul] at h
  exact hi ((zero i).mpr (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (nz _))))

end CatLib.SmallGlobal
