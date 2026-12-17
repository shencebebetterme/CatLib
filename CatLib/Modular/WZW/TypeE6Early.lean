/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:38:06 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeContraction
public import CatLib.Modular.WZW.TypeE6Orbit
public import CatLib.Modular.WZW.TypeE6Induction

/-! # Occurrence of the preferred E₆ summands

Both minuscule orbits have a chain from the highest weight to each
level-raising step, with a second branch through node one. The
preferred predecessor ensures that the target has coordinate zero
on each simple root used by its chain.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open CategoryTheory MonoidalCategory Limits DynkinType
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k l : ℕ} (hk : 1 ≤ k)

def Early (x : Weight .E₆ l) (s : Bool) (i : Fin 27) : Prop :=
  if s then
    i = 0 ∨
      (i = 1 ∧ x.val 0 = 0) ∨
      (i = 2 ∧ x.val 2 = 0 ∧ x.val 0 = 0) ∨
      (i = 3 ∧ x.val 3 = 0 ∧ x.val 2 = 0 ∧ x.val 0 = 0) ∨
      (i = 4 ∧ x.val 4 = 0 ∧ x.val 3 = 0 ∧ x.val 2 = 0 ∧ x.val 0 = 0) ∨
      (i = 5 ∧ x.val 5 = 0 ∧ x.val 4 = 0 ∧ x.val 3 = 0 ∧ x.val 2 = 0 ∧ x.val 0 = 0) ∨
      (i = 6 ∧ x.val 1 = 0 ∧ x.val 3 = 0 ∧ x.val 2 = 0 ∧ x.val 0 = 0)
  else
    i = 26 ∨
      (i = 25 ∧ x.val 5 = 0) ∨
      (i = 24 ∧ x.val 4 = 0 ∧ x.val 5 = 0) ∨
      (i = 23 ∧ x.val 3 = 0 ∧ x.val 4 = 0 ∧ x.val 5 = 0) ∨
      (i = 22 ∧ x.val 2 = 0 ∧ x.val 3 = 0 ∧ x.val 4 = 0 ∧ x.val 5 = 0) ∨
      (i = 21 ∧ x.val 0 = 0 ∧ x.val 2 = 0 ∧ x.val 3 = 0 ∧ x.val 4 = 0 ∧ x.val 5 = 0) ∨
      (i = 20 ∧ x.val 1 = 0 ∧ x.val 3 = 0 ∧ x.val 4 = 0 ∧ x.val 5 = 0)

private theorem pathA₀ (x : Weight .E₆ l) :
    MinusculePath .E₆ x.degree (step (true,0)) :=
  .top (by decide)

private theorem pathA₁ (x : Weight .E₆ l) (h₀ : x.val 0 = 0) :
    MinusculePath .E₆ x.degree (step (true,1)) :=
  .up 0 (by simp [Weight.degree,h₀]) (by decide) (by decide) (by decide) (by decide)
    (pathA₀ x)

private theorem pathA₂ (x : Weight .E₆ l) (h₂ : x.val 2 = 0) (h₀ : x.val 0 = 0) :
    MinusculePath .E₆ x.degree (step (true,2)) :=
  .up 2 (by simp [Weight.degree,h₂]) (by decide) (by decide) (by decide) (by decide)
    (pathA₁ x h₀)

private theorem pathA₃ (x : Weight .E₆ l)
    (h₃ : x.val 3 = 0) (h₂ : x.val 2 = 0) (h₀ : x.val 0 = 0) :
    MinusculePath .E₆ x.degree (step (true,3)) :=
  .up 3 (by simp [Weight.degree,h₃]) (by decide) (by decide) (by decide) (by decide)
    (pathA₂ x h₂ h₀)

private theorem pathA₄ (x : Weight .E₆ l)
    (h₄ : x.val 4 = 0) (h₃ : x.val 3 = 0) (h₂ : x.val 2 = 0) (h₀ : x.val 0 = 0) :
    MinusculePath .E₆ x.degree (step (true,4)) :=
  .up 4 (by simp [Weight.degree,h₄]) (by decide) (by decide) (by decide) (by decide)
    (pathA₃ x h₃ h₂ h₀)

private theorem pathA₅ (x : Weight .E₆ l)
    (h₅ : x.val 5 = 0) (h₄ : x.val 4 = 0) (h₃ : x.val 3 = 0) (h₂ : x.val 2 = 0) (h₀ : x.val 0 = 0) :
    MinusculePath .E₆ x.degree (step (true,5)) :=
  .up 5 (by simp [Weight.degree,h₅]) (by decide) (by decide) (by decide) (by decide)
    (pathA₄ x h₄ h₃ h₂ h₀)

private theorem pathA₆ (x : Weight .E₆ l)
    (h₁ : x.val 1 = 0) (h₃ : x.val 3 = 0) (h₂ : x.val 2 = 0) (h₀ : x.val 0 = 0) :
    MinusculePath .E₆ x.degree (step (true,6)) :=
  .up 1 (by simp [Weight.degree,h₁]) (by decide) (by decide) (by decide) (by decide)
    (pathA₃ x h₃ h₂ h₀)

private theorem pathB₀ (x : Weight .E₆ l) :
    MinusculePath .E₆ x.degree (step (false,26)) :=
  .top (by decide)

private theorem pathB₁ (x : Weight .E₆ l) (h₅ : x.val 5 = 0) :
    MinusculePath .E₆ x.degree (step (false,25)) :=
  .up 5 (by simp [Weight.degree,h₅]) (by decide) (by decide) (by decide) (by decide)
    (pathB₀ x)

private theorem pathB₂ (x : Weight .E₆ l) (h₄ : x.val 4 = 0) (h₅ : x.val 5 = 0) :
    MinusculePath .E₆ x.degree (step (false,24)) :=
  .up 4 (by simp [Weight.degree,h₄]) (by decide) (by decide) (by decide) (by decide)
    (pathB₁ x h₅)

private theorem pathB₃ (x : Weight .E₆ l)
    (h₃ : x.val 3 = 0) (h₄ : x.val 4 = 0) (h₅ : x.val 5 = 0) :
    MinusculePath .E₆ x.degree (step (false,23)) :=
  .up 3 (by simp [Weight.degree,h₃]) (by decide) (by decide) (by decide) (by decide)
    (pathB₂ x h₄ h₅)

private theorem pathB₄ (x : Weight .E₆ l)
    (h₂ : x.val 2 = 0) (h₃ : x.val 3 = 0) (h₄ : x.val 4 = 0) (h₅ : x.val 5 = 0) :
    MinusculePath .E₆ x.degree (step (false,22)) :=
  .up 2 (by simp [Weight.degree,h₂]) (by decide) (by decide) (by decide) (by decide)
    (pathB₃ x h₃ h₄ h₅)

private theorem pathB₅ (x : Weight .E₆ l)
    (h₀ : x.val 0 = 0) (h₂ : x.val 2 = 0) (h₃ : x.val 3 = 0) (h₄ : x.val 4 = 0) (h₅ : x.val 5 = 0) :
    MinusculePath .E₆ x.degree (step (false,21)) :=
  .up 0 (by simp [Weight.degree,h₀]) (by decide) (by decide) (by decide) (by decide)
    (pathB₄ x h₂ h₃ h₄ h₅)

private theorem pathB₆ (x : Weight .E₆ l)
    (h₁ : x.val 1 = 0) (h₃ : x.val 3 = 0) (h₄ : x.val 4 = 0) (h₅ : x.val 5 = 0) :
    MinusculePath .E₆ x.degree (step (false,20)) :=
  .up 1 (by simp [Weight.degree,h₁]) (by decide) (by decide) (by decide) (by decide)
    (pathB₃ x h₃ h₄ h₅)

theorem path_of_early (x : Weight .E₆ l) (s : Bool) (i : Fin 27) (h : Early x s i) :
    MinusculePath .E₆ x.degree (step (s,i)) := by
  cases s <;> simp only [Early,Bool.false_eq_true,ite_false,ite_true] at h
  · rcases h with rfl |
      ⟨rfl,h₅⟩ |
      ⟨rfl,h₄,h₅⟩ |
      ⟨rfl,h₃,h₄,h₅⟩ |
      ⟨rfl,h₂,h₃,h₄,h₅⟩ |
      ⟨rfl,h₀,h₂,h₃,h₄,h₅⟩ |
      ⟨rfl,h₁,h₃,h₄,h₅⟩
    · exact pathB₀ x
    · exact pathB₁ x h₅
    · exact pathB₂ x h₄ h₅
    · exact pathB₃ x h₃ h₄ h₅
    · exact pathB₄ x h₂ h₃ h₄ h₅
    · exact pathB₅ x h₀ h₂ h₃ h₄ h₅
    · exact pathB₆ x h₁ h₃ h₄ h₅
  · rcases h with rfl |
      ⟨rfl,h₀⟩ |
      ⟨rfl,h₂,h₀⟩ |
      ⟨rfl,h₃,h₂,h₀⟩ |
      ⟨rfl,h₄,h₃,h₂,h₀⟩ |
      ⟨rfl,h₅,h₄,h₃,h₂,h₀⟩ |
      ⟨rfl,h₁,h₃,h₂,h₀⟩
    · exact pathA₀ x
    · exact pathA₁ x h₀
    · exact pathA₂ x h₂ h₀
    · exact pathA₃ x h₃ h₂ h₀
    · exact pathA₄ x h₄ h₃ h₂ h₀
    · exact pathA₅ x h₅ h₄ h₃ h₂ h₀
    · exact pathA₆ x h₁ h₃ h₂ h₀

theorem preferred_early (x : Weight .E₆ l) : Early x (preferred x).1 (preferred x).2 := by
  unfold preferred
  split_ifs <;> simp_all [Early]

theorem early_occurs (a : Weight .E₆ k) (x : Weight .E₆ (k+1)) (s : Bool) (i : Fin 27)
    (he : x.degree = a.degree + step (s,i)) (h : Early x s i)
    {m : ℕ} (f : Fin m → Weight .E₆ (k+1))
    (e : a.integrableModule ⊗ (vector hk s).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = x := by
  let r : (vector hk s).Orbit := ⟨_,vector_mem hk s i⟩
  have hr : E₆.dynkinCoordinates r.val = step (s,i) := Equiv.apply_symm_apply _ _
  exact MinusculePath.occurs hk a (vector hk s) (vector_minuscule hk s) x r
    (by rw [hr,he]) (by rw [hr]; exact path_of_early x s i h) f e

theorem preferred_occurs (a : Weight .E₆ k) (x : Weight .E₆ (k+1))
    (he : x.degree = a.degree + step (preferred x))
    {m : ℕ} (f : Fin m → Weight .E₆ (k+1))
    (e : a.integrableModule ⊗ (vector hk (preferred x).1).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = x :=
  early_occurs hk a x _ _ he (preferred_early x) f e

/-- The horizontal branch through node one occurs for every positive
initial coordinate there, including the case of equal twist phases. -/
theorem six_occurs (a : Weight .E₆ k) (x : Weight .E₆ (k+1))
    (he : x.degree = a.degree + step (true,6))
    (h₀ : x.val 0 = 0) (h₂ : x.val 2 = 0) (h₃ : x.val 3 = 0)
    {m : ℕ} (f : Fin m → Weight .E₆ (k+1))
    (e : a.integrableModule ⊗ (vector hk true).integrableModule ≅
      ⨁ fun j => (f j).closedModule hk) : ∃ j, f j = x := by
  let r : (vector hk true).Orbit := ⟨_,vector_mem hk true 6⟩
  refine MinusculePath.occurs_first hk a (vector hk true) (vector_minuscule hk true) x r
    (step (true,6)) (Equiv.apply_symm_apply _ _) he 1 (by decide) (by decide)
    (by decide) ?_ f e
  rw [show step (true,6) + E₆.cartan 1 = step (true,3) by decide]
  exact pathA₃ x h₃ h₂ h₀

end CatLib.WZW.TypeE6
