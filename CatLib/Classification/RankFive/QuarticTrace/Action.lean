/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:23 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Pair
public import CatLib.Classification.RankFive.QuarticTrace.Enumeration

/-! # Galois action on the real coefficients of the quartic orbit -/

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
local notation "L" => dimensionField C
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C

variable {γ : G}

open QuarticTrace
namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

open QuarticFourier

private theorem change_pair (x : Fin 4 → ℝ) (c : Bool) (i j : Fin 4)
    (hi : i ≠ 0) (pair : c = false ∨ i = 2) :
    coeff (x ∘ quarticMul c j) i =
      if j = 0 ∨ j = i then coeff x i else -coeff x i := by
  have cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases c
  · rcases cases i with rfl|rfl|rfl|rfl
    · exact (hi rfl).elim
    all_goals rcases cases j with rfl|rfl|rfl|rfl <;>
      norm_num [coeff,Fin.sum_univ_four,quarticMul] <;> ring
  · obtain rfl := pair.resolve_left (by decide)
    rcases cases j with rfl|rfl|rfl|rfl <;>
      norm_num [coeff,Fin.sum_univ_four,quarticMul] <;> ring

theorem coeff_mem (w : Fin 4 ≃ Γ) (i : Fin 4) : (coeff (p.ratio ∘ w) i : ℂ) ∈ L := by
  simp only [coeff,Function.comp_apply,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_sum,two_mul]
  have pair := (L).add_mem (p.ratio_mem (w 0)) (p.ratio_mem (w i))
  exact (L).sub_mem ((L).add_mem pair pair) ((L).sum_mem fun j _ => p.ratio_mem (w j))

theorem coeff_integral (w : Fin 4 ≃ Γ) (i : Fin 4) :
    IsIntegral ℤ (coeff (p.ratio ∘ w) i : ℂ) := by
  simp only [coeff,Function.comp_apply,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_sum,two_mul]
  have pair := (p.ratio_int (w 0)).add (p.ratio_int (w i))
  exact (pair.add pair).sub (IsIntegral.sum _ fun j _ => p.ratio_int (w j))

theorem shift (w : Fin 4 ≃ Γ) {c : Bool}
    (law : ∀ i j, w (quarticMul c i j) = w i * w j) (τ : G) :
    ∃ j, ∀ k, τ (p.ratio (w k) : ℂ) = (p.ratio (w (quarticMul c j k)) : ℂ) := by
  obtain ⟨j,h⟩ := w.surjective (τ.restrictNormal L)
  exact ⟨j,fun k => by rw [law,h,p.ratio_automorphism]⟩

theorem coeff_shift (w : Fin 4 ≃ Γ) {c : Bool} (i j : Fin 4)
    (hi : i ≠ 0) (pair : c = false ∨ i = 2) (τ : G)
    (act : ∀ k, τ (p.ratio (w k) : ℂ) = (p.ratio (w (quarticMul c j k)) : ℂ)) :
    τ (coeff (p.ratio ∘ w) i : ℂ) = if j = 0 ∨ j = i then
      (coeff (p.ratio ∘ w) i : ℂ) else -(coeff (p.ratio ∘ w) i : ℂ) := by
  have h := congrArg Complex.ofReal (change_pair (p.ratio ∘ w) c i j hi pair)
  split_ifs at h ⊢ <;> simpa only [coeff,Function.comp_apply,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_neg,two_mul,map_sub,
    map_add,map_sum,act] using h

theorem coeff_flip (w : Fin 4 ≃ Γ) {c : Bool}
    (law : ∀ i j, w (quarticMul c i j) = w i * w j)
    (i j : Fin 4) (hi : i ≠ 0) (pair : c = false ∨ i = 2) (hj : ¬(j = 0 ∨ j = i)) :
    σ (w j) (coeff (p.ratio ∘ w) i : ℂ) = -(coeff (p.ratio ∘ w) i : ℂ) := by
  rw [p.coeff_shift w i j hi pair _ (by intro k; rw [law,p.ratio_action]),ite_eq_right hj]

theorem coeff_square (w : Fin 4 ≃ Γ) {c : Bool}
    (law : ∀ i j, w (quarticMul c i j) = w i * w j)
    {t : ℕ} (tr : ∑ j, p.ratio (w j) = (t : ℝ)) (i : Fin 4)
    (hi : i ≠ 0) (pair : c = false ∨ i = 2) (ne : coeff (p.ratio ∘ w) i ≠ 0) :
    ∃ n : ℕ, coeff (p.ratio ∘ w) i ^ 2 = n ∧ ¬ IsSquare n ∧ n + 16*p.r^2 ≡ t^2 [MOD 4*p.b] := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, ¬ (j = 0 ∨ j = i) := by
    by_cases h : i = 1
    · subst i; exact ⟨2,by decide⟩
    exact ⟨1,by simp [Ne.symm h]⟩
  refine p.pair_square w tr i hi ne ?_ _ (p.coeff_flip w law i j hi pair hj)
  intro τ
  obtain ⟨k,act⟩ := p.shift w law τ
  rw [p.coeff_shift w i k hi pair τ act]
  split <;> simp

end QuarticDeficit
end CatLib.RankFive
