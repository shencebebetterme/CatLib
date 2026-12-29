/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:27:36 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuintic.IntegralBasis
public import CatLib.Classification.RankFive.PerfectQuintic.NormBound
public import CatLib.FusionCategory.Codegree.PositivePivot
public import CatLib.NumberTheory.CyclotomicLevel

/-! # The cyclotomic short vector as a simple dimension

The application of the integral trace calculation in Palcoux,
*Grothendieck rings of complex fusion categories, rank 5*, §14.2
(pp. 28–29), to the actual character table.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector
  Codegree InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "A" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

namespace PerfectQuintic
open FusionCenter
variable (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 5)

attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "σ" => dimensionFieldLift C
local notation "X" => perronReciprocal C
set_option quotPrecheck false
local notation "Xr" => (fun g : dimensionField C ≃ₐ[ℚ] dimensionField C =>
  (g (perronReciprocal C) : ℂ).re)

open scoped IntermediateField
variable {ζ : ℂ} (root : IsPrimitiveRoot ζ 11)
    (inc : dimensionField C ≤ ℚ⟮ζ⟯)
    (r : Fin 5 ≃ SimpleClass C) (τ : Fin 5 → ℂ ≃ₐ[ℚ] ℂ)
    (e : Fin 5 ≃ (dimensionField C ≃ₐ[ℚ] dimensionField C))
    (ext : ∀ i (x : dimensionField C), τ i x = (e i x : ℂ))
local notation "b" => (fun j : Fin 5 => (fusionFPDim ℂ (SimpleClass.rep (r j)) : ℂ))

include rank irr e ext in
private theorem rows (i k : Fin 5) :
    ∑ j, τ i (b j) * τ k (b j) = if i = k then τ i D else 0 := by
  let ψ (a : Fin 5) := (σ (e a)).toRingHom.comp d
  have inj : Function.Injective ψ :=
    (perron_lift_injective rank irr σ (dimensionFieldLift_apply C)).comp e.injective
  have val (a j : Fin 5) : ψ a (GrothendieckRing.of (r j).rep) = τ a (b j) := by
    dsimp only [ψ]
    rw [RingHom.comp_apply, RingHom.comp_apply, fusionFPCharacter_of]
    have x : b j ∈ K := fp_mem_dimensionField rank irr _
    exact (dimensionFieldLift_apply C _ ⟨_, x⟩).trans ((ext a ⟨_, x⟩).symm)
  have real (j : Fin 5) : conj (τ k (b j)) = τ k (b j) :=
    dimensionField_conjugates_real C ⟨_, fp_mem_dimensionField rank irr (r j)⟩ _
  have f : dualCodegree (ψ i) = τ i D := by
    dsimp only [ψ]
    rw [dualCodegree_comp, fp_codegree]
    exact (dimensionFieldLift_apply C (e i) ⟨_, globalFPDim_mem_dimensionField⟩).trans
      ((ext i ⟨_, globalFPDim_mem_dimensionField⟩).symm)
  have eq := cross_character (ψ i) (ψ k)
  rw [← r.sum_comp] at eq
  simpa only [val, real, inj.eq_iff, f] using eq

private theorem ratios (pu : IsPseudoUnitary C) (i k : Fin 5) :
    IsIntegral ℤ (τ i D / τ k D) := by
  have hi := pu.codegree_dNumber ((τ i).toRingHom.comp d) ((τ i).symm.trans (τ k))
  rw [dualCodegree_comp, fp_codegree] at hi
  change IsIntegral ℤ (τ i D / τ k ((τ i).symm (τ i D))) at hi
  rwa [AlgEquiv.symm_apply_apply] at hi

include rank irr deg root inc

theorem nontrivial_short (pu : IsPseudoUnitary C) {n : ℕ} (odd : Odd n) (lt : n < 11 ^ 6)
    (norm : ∏ g : G, σ g D = (n : ℂ)) :
    ∃ j : I, j ≠ o ∧ fusionFPDim ℂ j.rep ≤ 2 := by
  obtain ⟨τ, e, power, lift⟩ := real_prime_power_labels (m := 5) (by decide) root K deg inc
    (fun x => dimensionField_conjugates_real C x 1)
  have global (j : Fin 5) : τ j D = σ (e j) D :=
    (lift j ⟨_, globalFPDim_mem_dimensionField⟩).trans
      (dimensionFieldLift_apply C _ ⟨_, globalFPDim_mem_dimensionField⟩).symm
  have norm' : ∏ j : Fin 5, τ j D = (n : ℂ) := by
    simp_rw [global]
    rw [← norm, ← e.prod_comp]
  have m : ∑ j : Fin 5, (τ j D)⁻¹ = 1 := by
    have a := congrArg Complex.ofReal (mass rank irr deg)
    rw [Complex.ofReal_sum, Complex.ofReal_one, ← e.sum_comp] at a
    simp only [perronReciprocal_real] at a
    simp only [perronReciprocal_orbit] at a
    simpa only [global] using a
  let l := Fintype.equivFinOfCardEq rank
  let v (j : Fin 5) := (fusionFPDim ℂ (l.symm j).rep : ℂ)
  have int (j : Fin 5) : IsIntegral ℤ (v j) := by
    have a := grothendieck_character_isIntegral d (GrothendieckRing.of (l.symm j).rep)
    rw [RingHom.comp_apply, fusionFPCharacter_of] at a
    exact a
  have eq : D = ∑ j : Fin 5, v j ^ 2 := by
    rw [fusionGlobalFPDim_eq_sum, Complex.ofReal_sum, ← l.symm.sum_comp]
    simp only [v, Complex.ofReal_pow]
  obtain ⟨j, small, neq⟩ := short_element root τ power D v
    (fun _ => Complex.conj_ofReal _) (fun j => inc (fp_mem_dimensionField rank irr (l.symm j)))
    int eq (rows rank irr l.symm τ e lift)
      (by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne') m (ratios τ pu)
      norm' odd lt
  refine ⟨l.symm j, fun hj => neq ?_, ?_⟩
  · dsimp only [v]
    rw [hj, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit, Complex.ofReal_one, one_pow]
  · dsimp only [v] at small
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (SmallGenerator.dim_pos _)] at small
    exact small

end PerfectQuintic
end CatLib.RankFive
