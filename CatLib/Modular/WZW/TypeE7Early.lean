/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:32:17 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeContraction
public import CatLib.Modular.WZW.TypeE7Orbit

/-! # Closed summands along the initial E₇ minuscule paths

The first seven positive shifts include both branches from node three.
Only the coordinates on the chosen path enter the argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open CategoryTheory MonoidalCategory Limits DynkinType
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ} (hk : 1 ≤ k)

private theorem path₀ (μ : Fin 7 → ℤ) :
    MinusculePath .E₇ μ (eps 0) :=
  .top (by decide)

private theorem path₁ (μ : Fin 7 → ℤ) (h₆ : μ 6 = 0) :
    MinusculePath .E₇ μ (eps 1) :=
  .up 6 h₆ (by decide) (by decide) (by decide) (by decide)
    (path₀ μ)

private theorem path₂ (μ : Fin 7 → ℤ) (h₅ : μ 5 = 0) (h₆ : μ 6 = 0) :
    MinusculePath .E₇ μ (eps 2) :=
  .up 5 h₅ (by decide) (by decide) (by decide) (by decide)
    (path₁ μ h₆)

private theorem path₃ (μ : Fin 7 → ℤ) (h₄ : μ 4 = 0) (h₅ : μ 5 = 0) (h₆ : μ 6 = 0) :
    MinusculePath .E₇ μ (eps 3) :=
  .up 4 h₄ (by decide) (by decide) (by decide) (by decide)
    (path₂ μ h₅ h₆)

private theorem path₄ (μ : Fin 7 → ℤ) (h₃ : μ 3 = 0) (h₄ : μ 4 = 0) (h₅ : μ 5 = 0) (h₆ : μ 6 = 0) :
    MinusculePath .E₇ μ (eps 4) :=
  .up 3 h₃ (by decide) (by decide) (by decide) (by decide)
    (path₃ μ h₄ h₅ h₆)

private theorem path₅ (μ : Fin 7 → ℤ) (h₂ : μ 2 = 0) (h₃ : μ 3 = 0) (h₄ : μ 4 = 0) (h₅ : μ 5 = 0) (h₆ : μ 6 = 0) :
    MinusculePath .E₇ μ (eps 5) :=
  .up 2 h₂ (by decide) (by decide) (by decide) (by decide)
    (path₄ μ h₃ h₄ h₅ h₆)

private theorem path₆ (μ : Fin 7 → ℤ) (h₁ : μ 1 = 0) (h₃ : μ 3 = 0) (h₄ : μ 4 = 0) (h₅ : μ 5 = 0) (h₆ : μ 6 = 0) :
    MinusculePath .E₇ μ (eps 6) :=
  .up 1 h₁ (by decide) (by decide) (by decide) (by decide)
    (path₄ μ h₃ h₄ h₅ h₆)

theorem early_occurs (a : Weight .E₇ k) (x : Weight .E₇ (k+1)) (i : Fin 28)
    (he : x.degree = a.degree + eps i)
    (h : i = 0 ∨
      (i = 1 ∧ a.val 6 = 1) ∨
      (i = 2 ∧ a.val 5 = 1 ∧ a.val 6 = 0) ∨
      (i = 3 ∧ a.val 4 = 1 ∧ a.val 5 = 0 ∧ a.val 6 = 0) ∨
      (i = 4 ∧ a.val 3 = 1 ∧ a.val 4 = 0 ∧ a.val 5 = 0 ∧ a.val 6 = 0) ∨
      (i = 5 ∧ a.val 2 = 1 ∧ a.val 3 = 0 ∧ a.val 4 = 0 ∧ a.val 5 = 0 ∧ a.val 6 = 0) ∨
      (i = 6 ∧ a.val 1 = 1 ∧ a.val 3 = 0 ∧ a.val 4 = 0 ∧ a.val 5 = 0 ∧ a.val 6 = 0))
    {m : ℕ} (f : Fin m → Weight .E₇ (k+1))
    (e : a.integrableModule ⊗ (vector hk).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = x := by
  let r : (vector hk).Orbit := ⟨_,vector_mem hk (true,i)⟩
  have hr : E₇.dynkinCoordinates r.val = eps i := Equiv.apply_symm_apply _ _
  refine MinusculePath.occurs hk a (vector hk) (vector_minuscule hk) x r
    (by rw [hr,he]) ?_ f e
  rw [hr,he]
  rcases h with rfl |
    ⟨rfl,h₆⟩ |
    ⟨rfl,h₅,h₆⟩ |
    ⟨rfl,h₄,h₅,h₆⟩ |
    ⟨rfl,h₃,h₄,h₅,h₆⟩ |
    ⟨rfl,h₂,h₃,h₄,h₅,h₆⟩ |
    ⟨rfl,h₁,h₃,h₄,h₅,h₆⟩
  · refine path₀ _
  · refine path₁ _ ?_
    all_goals simp [Pi.add_apply, Weight.degree, eps, h₆]
  · refine path₂ _ ?_ ?_
    all_goals simp [Pi.add_apply, Weight.degree, eps, h₅,h₆]
  · refine path₃ _ ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Weight.degree, eps, h₄,h₅,h₆]
  · refine path₄ _ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Weight.degree, eps, h₃,h₄,h₅,h₆]
  · refine path₅ _ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Weight.degree, eps, h₂,h₃,h₄,h₅,h₆]
  · refine path₆ _ ?_ ?_ ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Weight.degree, eps, h₁,h₃,h₄,h₅,h₆]

end CatLib.WZW.TypeE7
