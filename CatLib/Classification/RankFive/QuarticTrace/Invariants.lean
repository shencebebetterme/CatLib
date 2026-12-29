/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:41:58 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Action

/-!
# Integral invariants of the quartic action

The three nontrivial characters of the Klein group multiply to one.
For the cyclic action, the difference of opposite products and the
product of opposite differences both transform by the quadratic
character. Multiplying by the quadratic coefficient gives two integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)

variable {γ : G}

open QuarticTrace
namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

open QuarticFourier

private theorem integral_value {x : ℝ} (int : IsIntegral ℤ (x : ℂ))
    (fixed : ∀ τ : G, τ (x : ℂ) = (x : ℂ)) : ∃ z : ℤ, x = z := by
  obtain ⟨z,hz⟩ := integer_of_fixed_complex int fixed
  exact ⟨z,by exact_mod_cast hz.symm⟩

theorem klein_product (w : Fin 4 ≃ Γ)
    (law : ∀ i j, w (quarticMul false i j) = w i * w j) :
    ∃ z : ℤ, coeff (p.ratio ∘ w) 1 * coeff (p.ratio ∘ w) 2 *
      coeff (p.ratio ∘ w) 3 = z := by
  apply integral_value
  · rw [Complex.ofReal_mul,Complex.ofReal_mul]
    exact ((p.coeff_integral w 1).mul (p.coeff_integral w 2)).mul (p.coeff_integral w 3)
  intro τ
  obtain ⟨j,act⟩ := p.shift w law τ
  simp only [Complex.ofReal_mul,map_mul,p.coeff_shift w 1 j (by decide) (.inl rfl) τ act,
    p.coeff_shift w 2 j (by decide) (.inl rfl) τ act,
    p.coeff_shift w 3 j (by decide) (.inl rfl) τ act]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;> norm_num

theorem cycle_products (w : Fin 4 ≃ Γ) (law : ∀ i j, w (i+j) = w i * w j) :
    ∃ n : ℕ, p.ratio (w 0)*p.ratio (w 2) + p.ratio (w 1)*p.ratio (w 3) = n ∧
      n ≡ 2*p.r^2 [MOD p.b] := by
  have rep := ((p.represents_ratio (w 0)).mul (p.represents_ratio (w 2))).add
    ((p.represents_ratio (w 1)).mul (p.represents_ratio (w 3)))
  rw [← two_mul,← sq] at rep
  suffices ∃ n : ℕ, 0 < n ∧ p.ratio (w 0)*p.ratio (w 2) + p.ratio (w 1)*p.ratio (w 3) = n ∧
      n ≡ 2*p.r^2 [MOD p.b] by
    obtain ⟨n,_,h⟩ := this
    exact ⟨n,h⟩
  apply rep.natural (add_pos (mul_pos (p.ratio_pos _) (p.ratio_pos _))
    (mul_pos (p.ratio_pos _) (p.ratio_pos _)))
  intro τ
  obtain ⟨j,act⟩ := p.shift w (c := true) law τ
  simp only [Complex.ofReal_add,Complex.ofReal_mul,map_add,map_mul,act]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [quarticMul] <;> ring

theorem cycle_difference (w : Fin 4 ≃ Γ) (law : ∀ i j, w (i+j) = w i * w j) :
    ∃ z : ℤ, coeff (p.ratio ∘ w) 2 *
      (p.ratio (w 0)*p.ratio (w 2) - p.ratio (w 1)*p.ratio (w 3)) = z := by
  apply integral_value
  · simp only [Complex.ofReal_mul,Complex.ofReal_sub]
    exact (p.coeff_integral w 2).mul (((p.ratio_int _).mul (p.ratio_int _)).sub
      ((p.ratio_int _).mul (p.ratio_int _)))
  intro τ
  obtain ⟨j,act⟩ := p.shift w (c := true) law τ
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,map_sub,map_mul,act,
    p.coeff_shift w 2 j (by decide) (.inr rfl) τ act]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [quarticMul] <;> first | left; ring | ring

theorem cycle_alternant (w : Fin 4 ≃ Γ) (law : ∀ i j, w (i+j) = w i * w j) :
    ∃ z : ℤ, coeff (p.ratio ∘ w) 2 * (p.ratio (w 0)-p.ratio (w 2)) *
      (p.ratio (w 1)-p.ratio (w 3)) = z := by
  apply integral_value
  · simp only [Complex.ofReal_mul,Complex.ofReal_sub]
    exact ((p.coeff_integral w 2).mul ((p.ratio_int _).sub (p.ratio_int _))).mul
      ((p.ratio_int _).sub (p.ratio_int _))
  intro τ
  obtain ⟨j,act⟩ := p.shift w (c := true) law τ
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,map_sub,map_mul,act,
    p.coeff_shift w 2 j (by decide) (.inr rfl) τ act]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [quarticMul] <;> ring

end QuarticDeficit
end CatLib.RankFive
