/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:26:30 +08:00
-/
module

public import CatLib.FusionCategory.TwoSummandAlgebra.Product
public import CatLib.FusionCategory.Frobenius.ConnectedQuotient

/-! # A nonzero contraction makes a two-summand algebra separable -/

@[expose] public section
noncomputable section
namespace CatLib.TwoSummandAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
attribute [local instance] Abelian.hasFiniteBiproducts
variable {J : C}

local notation "U" => 𝟙_ C
local notation "A" => (U) ⊞ J
local notation "i" => (biprod.inl : (U) ⟶ (A))
local notation "j" => (biprod.inr : J ⟶ (A))
local notation "r" => (biprod.fst : (A) ⟶ (U))
local notation "s" => (biprod.snd : (A) ⟶ J)


set_option maxHeartbeats 750000

variable [Simple J] (distinct : ¬ Nonempty (J ≅ (𝟙_ C)))
  (q : J ⊗ J ⟶ 𝟙_ C) (p : J ⊗ J ⟶ J) (nz : q ≠ 0)
  (scalar : p ▷ J ≫ q = (α_ J J J).hom ≫ J ◁ p ≫ q)
  (vector : q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p =
    (α_ J J J).hom ≫ (J ◁ q ≫ (ρ_ J).hom + J ◁ p ≫ p))

include distinct nz

theorem simple_regular :
    letI := algebra q p scalar vector
    Simple (RightModules.regular (A)) := by
  let := algebra q p scalar vector
  let : Simple (U) := FusionCategory.simpleUnit ℂ
  have n : 𝟙 (A) ≠ 0 := by
    intro z
    exact id_nonzero (U) (by simpa using congrArg (fun f => i ≫ f ≫ r) z)
  apply Frobenius.SimpleQuotient.regular_simple ℂ _ n
  rintro Y f mf hf ⟨u,hu⟩
  change u ≫ f = f ▷ (A) ≫ product (square q p) at hu
  suffices ∃ v : (U) ⟶ Y, v ≫ f = i by
    obtain ⟨v,hv⟩ := this
    have w : (v ▷ (A) ≫ u) ≫ f = (λ_ (A)).hom := by
      rw [Category.assoc,hu,← comp_whiskerRight_assoc,hv,one_product]
    exact epi_of_epi_fac w
  obtain ⟨Z,simple,g,mg⟩ := (LocallyFinite.finite_length (k:=ℂ) Y).exists_simple_mono
    (fun h => hf (h.eq_of_src f 0))
  by_cases h : g ≫ f ≫ r = 0
  · have hs : g ≫ f ≫ s ≠ 0 := by
      intro z
      have zero : g ≫ f = 0 := by apply biprod.hom_ext <;> simp [h,z]
      exact id_nonzero Z ((cancel_mono (g ≫ f)).mp (by simp [zero]))
    let := isIso_of_hom_simple hs
    let v := inv (g ≫ f ≫ s) ≫ g
    have hv : v ≫ f = j := by
      apply biprod.hom_ext <;> simp [v,h]
    let w := (v ⊗ₘ j) ≫ u - p ≫ v
    have hw : w ≫ f = q ≫ i := by
      dsimp only [w]
      rw [Preadditive.sub_comp,Category.assoc,hu,tensorHom_comp_whiskerRight_assoc,hv,
        product_11,Category.assoc,hv,square,add_sub_cancel_right]
    let := epi_of_nonzero_to_simple nz
    let := FusionCategory.projective ℂ (U)
    exact ⟨Projective.factorThru (𝟙 (U)) q ≫ w, by
      rw [Category.assoc,hw,Projective.factorThru_comp_assoc,Category.id_comp]⟩
  · let := isIso_of_hom_simple h
    have z : g ≫ f ≫ s = 0 := by
      by_contra hn
      let := isIso_of_hom_simple hn
      exact distinct ⟨(asIso (g ≫ f ≫ s)).symm ≪≫ asIso (g ≫ f ≫ r)⟩
    exact ⟨inv (g ≫ f ≫ r) ≫ g, by apply biprod.hom_ext <;> simp [z]⟩

theorem separable :
    letI := algebra q p scalar vector
    IsSeparableAlgebraObject (A) := by
  let := algebra q p scalar vector
  let := simple_regular distinct q p nz scalar vector
  exact Frobenius.separable_of_simple_regular ℂ _

end CatLib.TwoSummandAlgebra
