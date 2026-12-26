/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:31:20 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.NegativeCharacter
public import CatLib.FusionCategory.NearIntegral.Spectrum.Centralizer

/-! # Weak integrality detected by the centralizer of the ordinary lifts -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "D" => fusionFPDim ℂ ρ.rep
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "B" => fusionBasedRingData (C:=C) ℂ
attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
include h


open ModularDimension

theorem negative_difference (dim : pivotalDimension ℂ p ρ.rep = (D:ℂ)) (X : C) :
    h.negativeCharacter (of X) - pivotalDimension ℂ p X =
    (Module.finrank ℂ (ρ.rep ⟶ X) : ℂ) * ((κ:ℂ) - 2 * (D:ℂ)) := by
  rw [of_eq_sum_simples ℂ,map_sum,pivotalDimension_sum_simples,← sum_sub_distrib,sum_eq_single_of_mem ρ (mem_univ _)]
  · rw [zsmul_eq_mul,map_mul,map_intCast,Int.cast_natCast,h.negative_exceptional,
      Complex.ofReal_sub,Complex.ofReal_natCast,dim]
    ring
  · intro i _ ne
    rw [zsmul_eq_mul,map_mul,map_intCast,Int.cast_natCast,h.negative_ordinary ne,
      h.pivotal_dimension p ne,sub_self]

variable [Fintype (SimpleClass (Center C))] {U : ClosedSimpleClasses ℂ C}
    (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => U.tensorPreimage (Center.forget C)
include mem
theorem negative_generator (hs : p.IsSpherical)
    (dim : pivotalDimension ℂ p ρ.rep = (D:ℂ)) (b : L)
    (line : Line p b h.negativeCharacter) :
    (∀ i : L, Centralizes i.rep b.rep ↔ coeff i ρ = 0) ∧
    ∀ E : ClosedSimpleClasses ℂ (Center C), (T).centralizer ≤ E ↔ E.mem b := by
  let r := ribbonCenterOfSpherical ℂ p hs
  let χ := fun i : L => h.negativeCharacter (of i.rep.1)
  have row (i : L) : r.sMatrix ℂ b i = ribbonSimpleDimension r b * χ i := by
    have q := DFunLike.congr_fun (line.row r (centerBraidingTwist_induced p)) (of i.rep)
    rw [RingHom.comp_apply,forgetRingHom_of,hopfLinkCharacter_simple,
      ribbonTrace_id_eq_ribbonSimpleDimension] at q
    exact ((eq_div_iff (ribbonSimpleDimension_ne_zero r b)).mp q).symm.trans (mul_comm _ _)
  have ne : (κ:ℂ) - 2 * (D:ℂ) ≠ 0 := by
    suffices (κ:ℝ) - 2 * D ≠ 0 by exact_mod_cast this
    have np : (0:ℝ) < N := by exact_mod_cast h.mass_positive
    intro e
    nlinarith [h.fp_square]
  have fixed (i : L) : (T).mem i ↔ χ i = ribbonSimpleDimension r i := by
    rw [Spectrum.Column.preimage mem,← ribbonTrace_id_eq_ribbonSimpleDimension,
      centerDimension_eq_pivotalDimension p r (centerBraidingTwist_induced p)]
    dsimp only [χ]
    rw [← sub_eq_zero (a:=h.negativeCharacter _),h.negative_difference p dim,mul_eq_zero,or_iff_left ne,Nat.cast_eq_zero]
    rfl
  exact ⟨fun i => ((T).mem_iff_centralizes_row r χ row fixed i).symm.trans
    (Spectrum.Column.preimage mem i),
    (T).centralizer_generated_row r χ row (isMugerNondegenerate_center ℂ) fixed⟩


/-- The centralizer of the ordinary lifts always has a simple generator.
Its exceptional multiplicity is the quotient of κ by N. -/
theorem ordinary_generator :
    ∃ b : L, (coeff b ρ : ℤ) = (κ:ℤ) / N ∧
      (∀ i : L, Centralizes i.rep b.rep ↔ coeff i ρ = 0) ∧
      ∀ E : ClosedSimpleClasses ℂ (Center C), (T).centralizer ≤ E ↔ E.mem b := by
  by_cases weak : IsWeaklyIntegralFusion (C:=C) ℂ
  · obtain ⟨s,hs,dim,b,⟨line,_⟩,_⟩ := h.weak_negative_summand weak
    exact ⟨b,h.negative_multiplicity s hs (dim ρ) b line,
      h.negative_generator s mem hs (dim ρ) b line⟩
  obtain ⟨s,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,km⟩ := h.mass_dvd_kappa weak
  obtain ⟨z,⟨W⟩⟩ := Spectrum.exists_column h hs weak (m:=m) (km.trans (mul_comm _ _))
  refine ⟨z,?_,W.centralizes_iff mem,W.generated mem⟩
  rw [km,Int.mul_ediv_cancel_left _ h.mass_positive.ne']
  exact (W.masses h).2

/-- Weak integrality is equivalent to the ordinary lifts containing their
own Müger centralizer. -/
theorem weak_iff_ordinary_centralizer :
    IsWeaklyIntegralFusion (C:=C) ℂ ↔ (T).centralizer ≤ T := by
  obtain ⟨b,q,_,gen⟩ := h.ordinary_generator mem
  rw [gen,Spectrum.Column.preimage mem,h.weak_iff_kappa_lt,
    ← Nat.cast_eq_zero (R:=ℤ),q]
  exact ⟨Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _),fun e =>
    by
      have t := Int.emod_lt_of_pos (κ:ℤ) h.mass_positive
      rwa [Int.emod_def,e,mul_zero,sub_zero] at t⟩

end CatLib.IsNearIntegralAt
