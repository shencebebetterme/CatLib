/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:57:52 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BraidedWeights

/-!
# Galois action on the two mass distributions

The normalized character table of paired transfers permutes both signed
and Frobenius–Perron weights. Evaluating integral signed ring elements
on all rows also controls mixed traces of conjugate weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]
local notation "F" => fusionGlobalFPDim (C := C) ℂ

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

/-- Conjugation on the complete signed character table. -/
def signedPerm : G →* Equiv.Perm I :=
  let e := Equiv.ofBijective _ (signedCharacter_bijective nd)
  let act (σ : G) (i : I) := e.symm (σ.toRingEquiv.toRingHom.comp (e i))
  have a (σ : G) (i : I) (z : signedGrothendieckRing C) :
      e (act σ i) z = σ (e i z) := by rw [show e (act σ i) = _ from e.apply_symm_apply _]; rfl
  { toFun σ :=
      { toFun := act σ
        invFun := act σ.symm
        left_inv i := e.injective (RingHom.ext fun z => by rw [a,a,AlgEquiv.symm_apply_apply])
        right_inv i := e.injective (RingHom.ext fun z => by rw [a,a,AlgEquiv.apply_symm_apply]) }
    map_one' := Equiv.ext fun i => e.injective (RingHom.ext fun z => a 1 i z)
    map_mul' σ τ := Equiv.ext fun i =>
      e.injective (RingHom.ext fun z => (a (σ * τ) i z).trans
        ((a σ (act τ i) z).trans (congrArg σ (a τ i z))).symm) }


theorem signedCharacter_action (σ : G) (i : I) (z : signedGrothendieckRing C) :
    σ (signedCharacter nd i z) = signedCharacter nd (signedPerm nd σ i) z := by
  let e := Equiv.ofBijective _ (signedCharacter_bijective nd)
  exact congrArg (fun f : signedGrothendieckRing C →+* ℂ => f z)
    (e.apply_symm_apply (σ.toRingEquiv.toRingHom.comp (e i))).symm

theorem signedRow_action (σ : G) (i j : I) :
    σ (signedRow nd i j) = signedRow nd (signedPerm nd σ i) j :=
  signedCharacter_action nd σ i _

theorem signedMass_action (σ : G) (i : I) :
    σ (signedMass C i) = signedMass C (signedPerm nd σ i) := by
  apply inv_injective
  rw [← map_inv₀,← signedCharacter_codegree nd,← signedCharacter_codegree nd]
  simp only [signedQuotientCodegree,map_sum,map_mul,signedCharacter_action]

theorem perronMass_action (σ : G) (i : I) :
    σ (perronMass C i : ℂ) = (perronMass C (signedPerm nd σ i) : ℂ) := by
  obtain ⟨z,h⟩ := exists_perronColumn nd
  have g := signedCharacter_action nd σ i z
  rw [h,h,map_div₀,signedMass_action nd] at g
  exact (div_left_inj' (signedMass_ne _)).mp g


theorem perron_mass_ratio (σ : G) :
    ∃ z : signedGrothendieckRing C, ∀ i, signedCharacter nd i z =
      (perronMass C i : ℂ) / σ (signedMass C i) := by
  obtain ⟨u,hu⟩ := exists_mass_unit nd σ
  obtain ⟨w,hw⟩ := exists_perronColumn nd
  refine ⟨w * ↑(u⁻¹), fun i => ?_⟩
  have n := (u.isUnit.map (signedCharacter nd i)).ne_zero
  apply mul_right_cancel₀ n
  rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hw,hu]
  rw [div_mul_div_cancel₀ ((map_ne_zero σ).mpr (signedMass_ne _))]

include nd in
theorem mass_ratio_integral (σ : G) (i : I) :
    IsIntegral ℤ ((perronMass C i : ℂ) / σ (signedMass C i)) := by
  obtain ⟨z,h⟩ := perron_mass_ratio nd σ
  rw [← h]
  exact signedCharacter_integral nd i z

include nd in
theorem mixed_mass_integer (σ τ : G) :
    ∃ n : ℤ, ∑ i, τ (signedMass C i) * ((perronMass C i : ℂ) / σ (signedMass C i)) = n := by
  obtain ⟨z,h⟩ := perron_mass_ratio nd σ
  obtain ⟨u,g⟩ := exists_mass_unit nd τ
  obtain ⟨n,e⟩ := signedCharacter_vacuum_integer nd (u * z)
  refine ⟨n,?_⟩
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,h,g,← mul_assoc,mul_div_cancel₀ _ (signedMass_ne _)]


end CatLib.IntrinsicSphericalization
