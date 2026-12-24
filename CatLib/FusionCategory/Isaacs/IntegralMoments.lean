/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:32:55 +08:00
-/
module

public import CatLib.FusionCategory.Isaacs.JointMoment

/-! # Integral character sums characterize the Isaacs property

Etingof, Nikshych and Ostrik, Theorem 5.5. In the reverse direction,
it suffices to test a full character table in the first slot, the
dimension character in the second, and repeated copies of one
character in the remaining slots. The proof uses a single denominator
for all powers, obtained by column inversion.
-/

@[expose] public section
noncomputable section
namespace CatLib.SphericalCharacter
open CategoryTheory MonoidalCategory FusionCenter InducedUnit GrothendieckRing
open scoped Classical ComplexOrder
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 125000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "K" => GrothendieckRing C
local notation "I" => SimpleClass C

open CharacterProjector

theorem column_inversion (χ : I → K →+* ℂ) (inj : Function.Injective χ) (y : I → ℂ) (i : I) :
    ∑ a, classDim p hs (χ a) * star (χ a (of i.rep)) * (∑ j : I, χ a (of j.rep) * y j) =
      globalDim p * y i := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,column p hs χ inj,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

include hs in
theorem integral_of_character_powers (χ : I → K →+* ℂ) (inj : Function.Injective χ)
    (x : I → ℂ) (h : ∀ a (n : ℕ), 0 < n → IsIntegral ℤ
      (∑ j : I, χ a (of j.rep) * pivotalDimension ℂ p j.rep * x j ^ n)) (i : I) :
    IsIntegral ℤ (x i) := by
  have d : pivotalDimension ℂ p i.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep)
  apply integral_of_scaled_powers (mul_ne_zero (globalDim_pos p hs).ne' d)
    ((globalDim_integral p).mul (pivotalDimension_isIntegral ℂ p i.rep)).isAlgebraic
  intro n hn
  rw [mul_assoc,← column_inversion p hs χ inj (fun j => pivotalDimension ℂ p j.rep * x j ^ n)]
  apply IsIntegral.sum
  intro a _
  rw [← character_dual]
  refine ((classDim_integral p hs (χ a)).mul (grothendieck_character_isIntegral _ _)).mul ?_
  simpa only [mul_assoc] using h a n hn

variable {p hs} {s : ℚ}

/-- The forward direction holds without commutativity. -/
theorem IsIsaacsAt.integral_joint (h : IsIsaacsAt p hs s)
    {J : Type*} [Fintype J] (χ ψ : K →+* ℂ) (η : J → K →+* ℂ) :
    IsIntegral ℤ (joint p hs s χ ψ η / (classDim p hs χ * classDim p hs ψ) ^ (1 - (s : ℂ))) := by
  rw [joint_quotient]
  apply IsIntegral.sum
  intro i _
  exact ((grothendieck_character_isIntegral χ _).mul
    (grothendieck_character_isIntegral ψ _)).mul (IsIntegral.prod _ (fun j _ => h _ _))

theorem isaacs_of_repeated (χ : I → K →+* ℂ) (inj : Function.Injective χ)
    (h : ∀ a (ρ : K →+* ℂ) (n : ℕ), 0 < n → IsIntegral ℤ
      (joint p hs s (χ a) (pivotalCharacter p) (fun _ : Fin n => ρ) /
        (classDim p hs (χ a) * classDim p hs (pivotalCharacter p)) ^ (1 - (s : ℂ)))) :
    IsIsaacsAt p hs s := by
  apply isaacs_of_simples
  intro ρ i
  apply integral_of_character_powers p hs χ inj (fun j => value p hs s ρ j.rep) _ i
  intro a n hn
  simpa only [joint_quotient,pivotalCharacter_of,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin] using h a ρ n hn

/-- Every arity `n+2` and every choice of characters. -/
theorem isaacs_iff_integral_joint [IsMulCommutative (GrothendieckRing C)] :
    IsIsaacsAt p hs s ↔ ∀ (n : ℕ) (χ ψ : K →+* ℂ) (η : Fin n → K →+* ℂ), IsIntegral ℤ
      (joint p hs s χ ψ η / (classDim p hs χ * classDim p hs ψ) ^ (1 - (s : ℂ))) := by
  obtain ⟨χ,inj⟩ := full_table p
  exact ⟨fun h _ => h.integral_joint,fun h =>
    isaacs_of_repeated χ inj (fun a ρ n _ => h n _ _ _)⟩

end CatLib.SphericalCharacter
