/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:31:59 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.Kinds

/-!
# Recovering the fermionic braiding from the Ising hexagons

Kitaev's gauge has associator parameter `κ / √2`. No braiding involving a
fermion is fixed in advance. The two hexagons themselves force the self-crossing
to be `-1` and the monodromy with the spin object to be `-1`. This allows
the general solution to use the marked Ising classification.

The statement follows quantum-topology 4934c65, R0489, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.Sixteen
open FSymbol TambaraYamagami
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Kitaev

abbrev RSymbols := IsingLabel → IsingLabel → IsingLabel → ℂ

/-- In the Tambara–Yamagami presentation the sign is the Frobenius–Schur indicator. -/
def associator (κ : ℂ) :=
  TambaraYamagami.fSymbol (fun a b => isingChar a b) (κ / (Real.sqrt 2 : ℂ))

local notation "𝟙ᵢ" => (some 1 : IsingLabel)
local notation "ψ" => isingFermion
local notation "σ" => (none : IsingLabel)
local notation "N" => (TambaraYamagami.fusion (A := Multiplicative (ZMod 2)))

variable {κ : ℂ} {R R' : RSymbols}

private theorem mul_inv (inv : IsInverseBraiding N R R') (a b c) (t : N a b c) :
    R a b c * R' b a c = 1 := (inv a b c).trans (ite_eq_left t)

private theorem nonzero (inv : IsInverseBraiding N R R') (a b c) (t : N a b c) :
    R a b c ≠ 0 := left_ne_zero_of_mul (show R a b c * R' b a c ≠ 0 by
  rw [mul_inv inv a b c t]; exact one_ne_zero)

private theorem right_unit (hex : HexagonForward (associator κ) R)
    (ne : ∀ a b c, N a b c → R a b c ≠ 0) (a : IsingLabel) : R a 𝟙ᵢ a = 1 := by
  have e := hex a 𝟙ᵢ 𝟙ᵢ a a a
  rw [sum_isingLabel] at e
  have m := ne a 𝟙ᵢ a (by rcases isingLabel_eq a with rfl|rfl|rfl <;> decide)
  apply mul_left_cancel₀ m
  rw [mul_one]
  rcases isingLabel_eq a with rfl|rfl|rfl <;>
    simp [associator, TambaraYamagami.fSymbol] at e <;>
    exact e.symm

private theorem fermion_self (hex : HexagonForward (associator κ) R)
    (ne : ∀ a b c, N a b c → R a b c ≠ 0) : R ψ ψ 𝟙ᵢ = -1 := by
  have e := hex ψ ψ σ σ 𝟙ᵢ σ
  rw [sum_isingLabel] at e
  simp [associator, TambaraYamagami.fSymbol,
    ofAdd_one_mul_self, isingChar_ofAdd_one] at e
  apply mul_right_cancel₀ (ne ψ σ σ (by decide))
  linear_combination -e

theorem tau_sq (hκ : κ ^ 2 = 1) : 2 * (κ / (Real.sqrt 2 : ℂ)) ^ 2 = 1 := by
  rw [div_pow, hκ, ofReal_sqrt_two_sq]
  norm_num

private theorem vacuum_sq (hκ : κ ^ 2 = 1) (hex : HexagonForward (associator κ) R)
    (ne : ∀ a b c, N a b c → R a b c ≠ 0) :
    R σ σ 𝟙ᵢ ^ 2 = κ / (Real.sqrt 2 : ℂ) * (1 + R σ ψ σ) := by
  have e := (hexagon_sigma_sigma_sigma hex).1
  rw [right_unit hex ne] at e
  have g := tau_sq hκ
  apply mul_left_cancel₀ (show κ / (Real.sqrt 2 : ℂ) ≠ 0 by
    intro z; rw [z] at g; norm_num at g)
  linear_combination -e

/-- The positive and negative hexagons force the spin sector to
anticentralize the nontrivial invertible sector. -/
theorem monodromy (hκ : κ ^ 2 = 1) (hex : HexagonForward (associator κ) R)
    (hex' : HexagonForward (associator κ) R') (inv : IsInverseBraiding N R R') :
    R ψ σ σ * R σ ψ σ = -1 := by
  have h := mul_inv inv
  have ne := nonzero inv
  have ne' := nonzero (inv.symm tyFusion_symm)
  have sq : R ψ σ σ ^ 2 = -1 := by
    rw [pow_two, ← hexagon_fermion_sigma_sigma hex, fermion_self hex ne]
  have a := h ψ σ σ (by decide)
  have b := congrArg (· ^ 2) (h σ σ 𝟙ᵢ (by decide))
  rw [mul_pow, vacuum_sq hκ hex ne, vacuum_sq hκ hex' ne', one_pow] at b
  have c : (1 + R σ ψ σ) * (1 + R' σ ψ σ) = 2 := by
    linear_combination 2 * b - (1 + R σ ψ σ) * (1 + R' σ ψ σ) * tau_sq hκ
  have q : (1 + R ψ σ σ) * (R σ ψ σ - R ψ σ σ) = 0 := by
    linear_combination R ψ σ σ * c - (1 + R σ ψ σ) * a - sq
  rcases mul_eq_zero.mp q with z|z
  · rw [eq_neg_of_add_eq_zero_right z] at sq
    norm_num at sq
  rw [sub_eq_zero.mp z, ← pow_two, sq]

/-- Keep only the admissible channels. Entries at the other triples play
no role in the hexagons. -/
def restrict (R : RSymbols) : RSymbols := fun x y z => if N x y z then R x y z else 0

private theorem hex_restrict (hex : HexagonForward (associator κ) R) :
    HexagonForward (associator κ) (restrict R) := by
  have hs : Supported N (associator κ) := TambaraYamagami.fSymbol_supported _ _
  refine hexagonForward_of_admissible hs tyFusion_symm
    (fun x y z h => ite_eq_right h) ?_
  intro s t u v x z h1 _ h3 _
  simp only [restrict, ite_eq_left h1, ite_eq_left h3]
  rw [← hex]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : associator κ s t u v x y = 0
  · simp [hy]
  rw [ite_eq_left (hs _ _ _ _ _ _ hy).2.2.2]

/-- All braidings in Kitaev's gauge, without any normalization assumed on
the vacuum or the fermion. There are no conditions on inadmissible labels. -/
theorem classify (hκ : κ ^ 2 = 1) (hex : HexagonForward (associator κ) R)
    (hex' : HexagonForward (associator κ) R') (inv : IsInverseBraiding N R R') :
    ∃ θ : ℂ, θ ^ 8 = -1 ∧ κ / (Real.sqrt 2 : ℂ) = isingTau θ ∧
      (∀ a b c, N a b c → R a b c = isingR θ a b c) ∧
      θ * (Real.sqrt 2 : ℂ) = R σ σ 𝟙ᵢ + R σ σ ψ := by
  have h := mul_inv inv
  have ne := nonzero inv
  have ne' := nonzero (inv.symm tyFusion_symm)
  have rest (a b c) (t : N a b c) : restrict R a b c = R a b c := ite_eq_left t
  have l (s : IsingLabel) : restrict R 𝟙ᵢ s s = 1 := by
    have t : N 𝟙ᵢ s s := by rcases isingLabel_eq s with rfl|rfl|rfl <;> decide
    have a := h 𝟙ᵢ s s t
    rw [right_unit hex' ne', mul_one] at a
    exact (rest _ _ _ t).trans a
  have r (s : IsingLabel) : restrict R s 𝟙ᵢ s = 1 :=
    (rest _ _ _ (by rcases isingLabel_eq s with rfl|rfl|rfl <;> decide)).trans (right_unit hex ne s)
  obtain ⟨θ,hθ,t,q,e⟩ := exists_eq_isingR (tau_sq hκ) (hex_restrict hex)
    (fun a b c h => ite_eq_right h) l r
    ((rest _ _ _ (by decide)).trans (fermion_self hex ne))
    (by rw [rest _ _ _ (by decide), rest _ _ _ (by decide)]; exact monodromy hκ hex hex' inv)
    (by rw [rest _ _ _ (by decide)]; exact ne _ _ _ (by decide))
  rw [rest _ _ _ (by decide), rest _ _ _ (by decide)] at e
  exact ⟨θ, hθ, t, fun a b c t => (rest a b c t).symm.trans (by rw [q]), e⟩

end Kitaev
end CatLib.TensorCategory.Sixteen
