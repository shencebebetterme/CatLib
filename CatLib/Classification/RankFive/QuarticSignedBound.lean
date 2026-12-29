/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:34:07 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticProfile
public import CatLib.Classification.RankFive.QuarticTrace.Conductors
public import CatLib.FusionCategory.Sphericalization.QuarticFourier
public import CatLib.FusionCategory.Indicators.SignedWeight

/-! # Signed orbit and conductor bound

The Galois orbit of the signed dimension character has size equal to
the field degree. Its conjugate rows have the same Fourier weight,
so the degree cancels in the signed conductor inequality. Changing
the maximal conjugate translates the Fourier coordinates by a unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable [Fintype (SimpleClass (Cover C))] [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "L" => dimensionField C
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "e" => signedDimensionCharacter C
local notation "J" => characterPerm (signedGrothendieckRing C)
local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "f" => signedQuotientCodegree C
local notation "D" => Cover C
local notation "T" => (ribbonCenterOfSpherical ℂ (coverPivotal C) (coverPivotal_spherical C))
local notation "N" => ribbonTwistLevel (T)
local notation "π" => dimensionGaloisQuotient C
local notation "sg" => signedReciprocal C
variable {γ : ℂ ≃ₐ[ℚ] ℂ}
open QuarticTrace

namespace SignedDeficit
variable (p : SignedDeficit C γ)
include p

variable [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))]

/-- The Fourier coefficient of the reciprocal signed dimension. -/
theorem reciprocal_bound (η : Γ →* ℂˣ) :
    let := Fintype.ofFinite (Γ)
    let c := DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp (π)))
    ‖∑ a : Γ, (η a:ℂ)*(a (sg):ℂ)‖^2 ≤ (c.gcd 4:ℝ)/c := by
  let := Fintype.ofFinite (Γ)
  let E : L := ⟨f (e),signedQuotientCodegree_mem C (e)⟩
  let χ : Empty ↪ (GrothendieckRing C →+* ℂ) := Function.Embedding.ofIsEmpty
  let ψ : Γ ↪ K := ⟨fun a => J (σ a) (e),p.signed_lift_injective⟩
  have bound := (dimensionField_character_conductor_bounds C χ ψ η).2.1
  have value (a : Γ) : f (ψ a) = (a E:ℂ) := by
    change f ((σ a).toRingHom.comp (e)) = _
    rw [← signedQuotientCodegree_conjugate]
    exact dimensionFieldLift_apply C a E
  have wt (a : Γ) : dimensionFieldFourierWeight C η
      ⟨f (ψ a),signedQuotientCodegree_mem C (ψ a)⟩ = dimensionFieldFourierWeight C η E :=
    (congrArg (dimensionFieldFourierWeight C η) (Subtype.ext (value a))).trans
      (dimensionFieldFourierWeight_conjugate η a E)
  simp only [wt,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,dimensionField_card C,
    dimensionDirichletCharacter,inverse_conductor] at bound
  have pos : (0:ℝ) < Module.finrank ℚ (L) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ (L))
  have small := le_of_mul_le_mul_left bound pos
  have val (a : Γ) : (a (sg):ℂ) = (a E:ℂ)⁻¹ := by
    change ((a (E⁻¹)):ℂ) = _
    rw [map_inv₀]
    rfl
  simp only [val]
  exact small


variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]

omit p [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))]
    [Fintype (SimpleClass (Cover C))] [Fintype (signedGrothendieckRing C →+* ℂ)] in
theorem translated_norm (η : Γ →* ℂˣ) (w : Fin 4 ≃ Γ) (a : Γ) (z : L) :
    ‖∑ i, (η (w i):ℂ)*((a*w i) z:ℂ)‖ = ‖∑ h : Γ, (η h:ℂ)*(h z:ℂ)‖ := by
  have unit : ‖(η a:ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card (Γ))
    · rw [← Units.val_pow_eq_pow_val,← map_pow,pow_card_eq_one,map_one,Units.val_one]
    · exact Fintype.card_ne_zero
  have key : (∑ h : Γ, (η h:ℂ)*(h z:ℂ)) =
      (η a:ℂ) * ∑ i, (η (w i):ℂ)*((a*w i) z:ℂ) := by
    rw [← Equiv.sum_comp (w.trans (Equiv.mulLeft a)),Finset.mul_sum]
    simp only [Equiv.trans_apply,Equiv.coe_mulLeft,map_mul,Units.val_mul,mul_assoc]
  rw [key,norm_mul,unit,one_mul]

variable {w : Fin 4 ≃ (dimensionField C ≃ₐ[ℚ] dimensionField C)} {q : Fin 4 → ℝ}
    (hq : ∀ i : Fin 4, q i = p.profile.q (characterPerm (signedGrothendieckRing C)
      (dimensionFieldLift C (w i)) (signedDimensionCharacter C)))
include hq
local notation "ρ" => γ.restrictNormal (L)

omit [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))]
    [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)] in
theorem weight_eq (i : Fin 4) : (q i:ℂ) = ((ρ*w i) (sg):ℂ) := by
  rw [hq]
  change (conjugateMass C γ (J (σ (w i)) (e)):ℂ) = _
  rw [conjugateMass_eq,characterPerm_apply,← signedQuotientCodegree_conjugate,
    AlgEquiv.mul_apply,AlgEquiv.restrictNormal_apply,← dimensionFieldLift_apply C,
    signedReciprocal_val,map_inv₀,map_inv₀]


omit [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)] in
theorem signed_bound (η : Γ →* ℂˣ) :
    let c := DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp (π)))
    ‖∑ i, (η (w i):ℂ)*(q i:ℂ)‖^2 ≤ (c.gcd 4:ℝ)/c := by
  let := Fintype.ofFinite (Γ)
  simp only [p.weight_eq hq]
  rw [translated_norm]
  exact p.reciprocal_bound η

omit [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))] in
theorem weight_sum (deg : Module.finrank ℚ (dimensionField C) = 4)
    {ψ : K} (out : ψ ∈ p.profile.orbitᶜ) {g : ℕ} (hg : f ψ = g) :
    ∑ i, q i = 1 - 1/(g:ℝ) := by
  have v : p.profile.q ψ = 1/(g:ℝ) := by
    apply Complex.ofReal_injective
    change (conjugateMass C γ ψ:ℂ) = _
    rw [conjugateMass_eq,hg,map_natCast,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
  have eq := p.profile.qsum
  rw [p.split_sum deg out,← w.sum_comp,v] at eq
  apply eq_sub_iff_add_eq.mpr
  simp only [hq]
  exact eq

end SignedDeficit
end CatLib.RankFive
