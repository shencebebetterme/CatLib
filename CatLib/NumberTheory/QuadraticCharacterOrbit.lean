/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:56 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicPullback
public import CatLib.NumberTheory.CongruenceProjection.Quadratic

/-! # Fourier coefficients on a group of order two

We record the sign directly on the Galois group, so that the level can
be changed without choosing a second cyclotomic lift. On a quadratic
field its conductor is a square multiple of the fundamental discriminant.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticCharacter
open scoped Classical
open CongruenceProjection
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [Fintype G] (card : Fintype.card G = 2)

include card in
theorem pair_univ {τ : G} (ne : τ ≠ 1) : Finset.univ = ({1,τ} : Finset G) := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [card, ne.symm]

include card in
theorem pair_cases {τ : G} (ne : τ ≠ 1) (g : G) : g = 1 ∨ g = τ := by
  have h := Finset.mem_univ g
  simpa only [pair_univ card ne, Finset.mem_insert, Finset.mem_singleton] using h

/-- The nontrivial character of a group of order two. -/
def sign : G →* ℂˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' g h := by
    by_cases eq : g = 1
    · simp [eq]
    rcases pair_cases card eq h with rfl | rfl
    · simp
    · have sq : h*h=1 := by rw [← sq, ← card, pow_card_eq_one]
      simp [eq, sq]

theorem sign_ne {τ : G} (ne : τ ≠ 1) : (sign card τ : ℂ) = -1 := by
  simp [sign, ne]

theorem difference {τ : G} (ne : τ ≠ 1) (f : G → ℂ) :
    ∑ g : G, (sign card g:ℂ) * f g = f 1 - f τ := by
  rw [pair_univ card ne, Finset.sum_pair ne.symm, sign_ne card ne]
  simp [sub_eq_add_neg]

variable {N : ℕ} (π : (ZMod N)ˣ →* G)

/-- The pullback sign at a chosen level. -/
def pull : DirichletCharacter ℂ N := MulChar.ofUnitHom ((sign card).comp π)

theorem pull_apply (u : (ZMod N)ˣ) : pull card π u = (sign card (π u):ℂ) := by
  rw [pull, MulChar.ofUnitHom_coe]
  rfl

theorem pull_even (neg : π (-1) = 1) : (pull card π).Even := by
  change pull card π ((-1 : (ZMod N)ˣ):ZMod N) = 1
  rw [pull_apply, neg, map_one, Units.val_one]

theorem pull_quadratic : (pull card π).IsQuadratic := by
  intro x
  by_cases unit : IsUnit x
  · obtain ⟨u, rfl⟩ := unit
    rw [pull_apply]
    by_cases h : π u = 1
    · simp [h]
    · exact Or.inr (Or.inr (sign_ne card h))
  exact Or.inl ((pull card π).map_nonunit unit)

theorem pull_sq (u : (ZMod N)ˣ) : ((pull card π).toUnitHom u)^2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, pull_apply,
    ← Units.val_pow_eq_pow_val, ← map_pow, ← card, pow_card_eq_one, map_one]

theorem pull_moves (surj : Function.Surjective π) {τ : G} (ne : τ ≠ 1) :
    ∃ u, (pull card π).toUnitHom u ≠ 1 := by
  obtain ⟨u, rfl⟩ := surj τ
  refine ⟨u, fun h => ?_⟩
  have h' := congrArg Units.val h
  rw [MulChar.coe_toUnitHom, pull_apply, sign_ne card ne, Units.val_one] at h'
  norm_num at h'

section
variable {K : IntermediateField ℚ ℂ}
local notation "A" => (K ≃ₐ[ℚ] K)
local notation "ζ" => ZMod.stdAddChar (1:ZMod N)

theorem pull_discriminant [NeZero N] [Fintype (K ≃ₐ[ℚ] K)] (size : Fintype.card A = 2)
    (ρ : (ZMod N)ˣ →* A)
    (neg : ρ (-1) = 1)
    (act : ∀ (u : (ZMod N)ˣ) (σ : ℂ ≃ₐ[ℚ] ℂ), σ ζ = ζ^(u:ZMod N).val →
      ∀ x : K, (ρ u x : ℂ) = σ x)
    {τ : A} (ne : τ ≠ 1) {m : ℕ} (sf : Squarefree m)
    (β : (Real.sqrt m : ℂ) ∈ K)
    (flip : (τ ⟨(Real.sqrt m : ℂ), β⟩ : ℂ) = -(Real.sqrt m : ℂ)) :
    ∃ k : ℤ, ((pull size ρ).conductor:ℤ) = fundamentalDiscriminant m * k^2 := by
  apply conductor_eq_fundamentalDiscriminant_mul_sq sf _ (pull_quadratic size ρ)
    (pull_even size ρ neg)
  intro σ
  let prim := stdAddChar_one_primitive N
  let u := prim.autToPow ℚ σ
  have power : σ ζ = ζ^(u:ZMod N).val := (prim.autToPow_spec ℚ σ).symm
  refine ⟨u, power.trans (stdAddChar_pow_val _), ?_⟩
  have e := act u σ power ⟨(Real.sqrt m : ℂ), β⟩
  change _ = σ (Real.sqrt m : ℂ) at e
  rw [← e, pull_apply]
  rcases pair_cases size ne (ρ u) with h | h
  · rw [h, map_one, Units.val_one, one_mul]
    rfl
  · rw [h, flip, sign_ne size ne, neg_one_mul]

end

end CatLib.QuadraticCharacter
