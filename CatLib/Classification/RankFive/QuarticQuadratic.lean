/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:36:09 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticSignedBound
public import CatLib.Classification.RankFive.QuarticTrace.PairBounds

/-! # The quadratic modes of the quartic signed table

In the biquadratic case at most one quadratic coefficient can exceed
the conductor-eight threshold. For cyclic quartic groups the unique
quadratic mode controls the square class of an alternating sum.

See S. Palcoux, *Grothendieck rings of rank 5*, §6.3.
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

open QuadraticCharacter

variable [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))]
    {w : Fin 4 ≃ (dimensionField C ≃ₐ[ℚ] dimensionField C)}

omit p [Fintype (signedGrothendieckRing C →+* ℂ)] in
theorem anti_square (cyc : ∀ i, w i = w 1 ^ i.val)
    {η : Γ →* ℂˣ} (mode : PairMode w 2 η)
    (eight : DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp (π))) = 8)
    (W : ℂ) (u : ℕ) (mem : W ∈ L) (flip : σ (w 1) W = -W) (sq : W^2 = u) :
    IsSquare (2*u) := by
  refine twice_isSquare_of_eight (MulChar.ofUnitHom (η.comp (π))) (mode.quadratic (π))
    (pull_even (π) (dimensionGaloisQuotient_neg_one C) η) eight sq ?_
  intro τ
  let root := stdAddChar_one_primitive (N)
  let a := root.autToPow ℚ τ
  refine ⟨a,(root.autToPow_spec ℚ τ).symm.trans (stdAddChar_pow_val _),?_⟩
  have eq : σ (π a) W = τ W :=
    (dimensionFieldLift_apply C (π a) ⟨W,mem⟩).trans
      (dimensionGaloisQuotient_apply C a τ (root.autToPow_spec ℚ τ).symm ⟨W,mem⟩)
  have pow (k : ℕ) : σ (w 1 ^ k) W = (-1:ℂ)^k * W := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_mul,dimensionFieldLift_one C mem]
    | succ k h =>
      rw [pow_succ',← dimensionFieldLift_mul C _ _ mem,h,map_mul,map_pow,map_neg,map_one,
        flip,pow_succ']
      ring
  rw [← eq,pull_val]
  obtain ⟨j,hj⟩ := w.surjective (π a)
  rw [← hj,mode j,cyc j,pow]
  fin_cases j <;> norm_num

variable {q : Fin 4 → ℝ}
    (hq : ∀ i : Fin 4, q i = p.profile.q (characterPerm (signedGrothendieckRing C)
      (dimensionFieldLift C (w i)) (signedDimensionCharacter C)))
include hq

theorem pair_estimate {i : Fin 4} (ne : i ≠ 0) {η : Γ →* ℂˣ} (mode : PairMode w i η) :
    let c := DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp (π)))
    (coeff q i)^2 ≤ 1 * ((c.gcd 4:ℝ)/c) := by
  have b := p.signed_bound hq η
  rw [mode.norm_sq ne] at b
  simpa only [one_mul] using b

theorem pair_threshold {i : Fin 4} (ne : i ≠ 0) {η : Γ →* ℂˣ} (mode : PairMode w i η)
    (high : ¬ (coeff q i)^2 ≤ 1/3) :
    DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp (π))) = 8 := by
  let c := DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp (π)))
  have size : 5 ≤ c := mode.five (π) (dimensionGaloisQuotient_surjective C) (dimensionGaloisQuotient_neg_one C)
  rcases ratio_cases (a:=1) (Or.inl ⟨rfl,size⟩) with lo|big
  · exact (high ((p.pair_estimate hq ne mode).trans (by simpa only [Nat.cast_one] using lo))).elim
  · exact big.2.2 rfl


private theorem klein_estimate (base : w 0 = 1) (klein : ∀ a : Γ, a^2 = 1) :
    |coeff q 1| ≤ 708/1000 ∧ (|coeff q 2| ≤ 578/1000 ∨ |coeff q 3| ≤ 578/1000) := by
  obtain ⟨η,hη⟩ := pair_mode w base (by decide : (1:Fin 4) ≠ 0) (klein _)
  obtain ⟨θ,hθ⟩ := pair_mode w base (by decide : (2:Fin 4) ≠ 0) (klein _)
  obtain ⟨φ,hφ⟩ := pair_mode w base (by decide : (3:Fin 4) ≠ 0) (klein _)
  have onto := dimensionGaloisQuotient_surjective C
  have even := dimensionGaloisQuotient_neg_one C
  constructor
  · apply bound_708 ((p.pair_estimate hq (by decide) hη).trans ?_)
    simpa only [Nat.cast_one] using ratio_half (a:=1) (Or.inl ⟨rfl,hη.five (π) onto even⟩)
  · by_cases h : (coeff q 2)^2 ≤ 1/3
    · exact Or.inl (bound_578 h)
    right
    apply bound_578
    by_contra high
    exact hθ.not_both_eight (π) onto even hφ (by decide) (by decide)
      (p.pair_threshold hq (by decide) hθ h) (p.pair_threshold hq (by decide) hφ high)

omit hq [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))] in
/-- The biquadratic branch. The three quadratic characters are distinct,
hence at least one of the last two has conductor other than eight. -/
theorem klein_bounds (w : Fin 4 ≃ Γ) (base : w 0 = 1) (q : Fin 4 → ℝ)
    (hq : ∀ i, q i = p.profile.q (J (σ (w i)) (e))) (klein : ∀ a : Γ, a^2 = 1) :
    |coeff q 1| ≤ 708/1000 ∧ (|coeff q 2| ≤ 578/1000 ∨ |coeff q 3| ≤ 578/1000) := by
  let := fusionCategory_center ℂ (Cover C)
  let : Finite (SimpleClass (Center (Cover C))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover C)))
  exact p.klein_estimate hq base klein

end SignedDeficit
end CatLib.RankFive
