/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:37:11 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticQuadratic

/-! # The indicator correction on the translated signed orbit

The maximal conjugate numbers the signed reciprocal weights. The second
indicator must be translated by the same automorphism before applying
the pair estimate (6.4) of S. Palcoux, *Grothendieck rings of rank 5*.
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

variable {w : Fin 4 ≃ (dimensionField C ≃ₐ[ℚ] dimensionField C)} {q : Fin 4 → ℝ}
    (hq : ∀ i : Fin 4, q i = p.profile.q (characterPerm (signedGrothendieckRing C)
      (dimensionFieldLift C (w i)) (signedDimensionCharacter C)))
include hq

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]

theorem translate_indicator (η : Γ →* ℂˣ) (z : L) (c : ℕ)
    (trace : (∑ a : Γ, (a z:ℂ).re) = 1)
    (norm : (∑ a : Γ, (a z:ℂ).re^2 / (a (sg):ℂ).re) ≤ 5)
    (joint : ‖∑ a : Γ, (η a:ℂ)*(a ((sg)+z):ℂ)‖ ≤ 2 / Real.sqrt c) :
    ∃ y : Fin 4 → ℝ, (∑ j, y j) = 1 ∧ (∑ j, (y j)^2/q j) ≤ 5 ∧
      ‖∑ i, (η (w i):ℂ)*((q+y) i:ℂ)‖^2 ≤ 4 / c := by
  let h := γ.restrictNormal (L)
  let b := w.trans (Equiv.mulLeft h)
  let y (i : Fin 4) := (b i z:ℂ).re
  have v (i) : (q i:ℂ) = (b i (sg):ℂ) := p.weight_eq hq i
  refine ⟨y,(b.sum_comp (fun a => (a z:ℂ).re)).trans trace,?_,?_⟩
  · have qr (i) : q i = (b i (sg):ℂ).re := by rw [← v,Complex.ofReal_re]
    simp only [qr]
    exact le_trans (b.sum_comp (fun a => (a z:ℂ).re^2 / (a (sg):ℂ).re)).le norm
  · have scale (i) : (y i:ℂ) = (b i z:ℂ) := by
      apply Complex.conj_eq_iff_re.mp
      rw [← dimensionFieldLift_apply C]
      exact dimensionField_conjugates_real C z _
    have eq (i) : ((q+y) i:ℂ) = ((h*w i) ((sg) + z):ℂ) := by
      rw [Pi.add_apply,Complex.ofReal_add,v,scale,map_add]
      rfl
    simp only [eq]
    rw [translated_norm]
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) joint 2)
    rw [div_pow,Real.sq_sqrt (by positivity)]
    norm_num


variable [IsFusionCategory ℂ (Center (Cover C))] [Fintype (SimpleClass (Center (Cover C)))]

theorem cyclic_indicator_bounds (base : w 0 = 1)
    (cyc : ∀ i : Fin 4, w i = w 1 ^ i.val) {g : ℕ}
    (mass : ∑ i, q i = 1 - 1/(g:ℝ))
    (joint : g = 4 → ∀ η : Γ →* ℂˣ,
      let c := DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp (π)))
      Even c → ∃ y : Fin 4 → ℝ, (∑ j, y j) = 1 ∧ (∑ j, (y j)^2/q j) ≤ 5 ∧
        ‖∑ i, (η (w i):ℂ)*((q+y) i:ℂ)‖^2 ≤ 4/c) :
    |coeff q 2| ≤ CyclicQuartic.cutoff g ∧
    |q 2 - q 0 + (q 3 - q 1)| ≤ CyclicQuartic.cutoff g ∧
    (q 2 - q 0)^2 + (q 3 - q 1)^2 ≤ 1/4 ∧
    ((coeff q 2)^2 ≤ 1/3 ∨
      ∀ (W : ℂ) (u : ℕ), W ∈ L → σ (w 1) W = -W → W^2 = u → IsSquare (2*u)) := by
  have four : w 1 ^ 4 = 1 := by
    have size : Fintype.card (Γ) = 4 := by rw [← Fintype.card_congr w,Fintype.card_fin]
    simpa only [size] using (pow_card_eq_one (x := w 1))
  have two : w 2 ^ 2 = 1 := by rw [cyc 2,← pow_mul]; exact four
  obtain ⟨η,mode⟩ := pair_mode w base (by decide : (2:Fin 4) ≠ 0) two
  obtain ⟨θ,move,ft⟩ := faithful_mode w cyc
  have onto := dimensionGaloisQuotient_surjective C
  have even := dimensionGaloisQuotient_neg_one C
  have pos (i) : 0 < q i := by rw [hq]; exact p.profile.qpos _
  have lower := mode.five (π) onto even
  have high := fifteen (π) onto even w move
  have signed := p.signed_bound hq θ
  rw [ft] at signed
  refine ⟨?_,?_,?_,?_⟩
  · apply cutoff_of_indicator (a:=1) (by decide : (2:Fin 4) ≠ 0) pos mass
      (Or.inl ⟨rfl,lower⟩)
    · simpa only [Nat.cast_one] using p.pair_estimate hq (by decide) mode
    · intro four ec
      obtain ⟨y,tr,norm,b⟩ := joint four η ec
      rw [mode.norm_sq (by decide)] at b
      exact ⟨y,tr,norm,by simpa only [Nat.cast_one,one_mul] using b⟩
  · rw [show q 2 - q 0 + (q 3 - q 1) = -coeff q 1 by rw [coeff,Fin.sum_univ_four];ring,
      abs_neg]
    apply cutoff_of_indicator (a:=2) (by decide : (1:Fin 4) ≠ 0) pos mass
      (Or.inr ⟨rfl,high⟩)
    · rw [Nat.cast_ofNat]
      exact (adjacent_sq q).trans (mul_le_mul_of_nonneg_left signed (by norm_num))
    · intro four ec
      obtain ⟨y,tr,norm,b⟩ := joint four θ ec
      rw [ft] at b
      refine ⟨y,tr,norm,?_⟩
      rw [Nat.cast_ofNat]
      exact (adjacent_sq _).trans (mul_le_mul_of_nonneg_left b (by norm_num))
  · have b := ratio_half (a:=2) (Or.inr ⟨rfl,high⟩)
    rw [Nat.cast_ofNat] at b
    linarith only [signed,b]
  · by_cases lo : (coeff q 2)^2 ≤ 1/3
    · exact Or.inl lo
    · exact Or.inr (anti_square cyc mode (p.pair_threshold hq (by decide) mode lo))

end SignedDeficit
end CatLib.RankFive
