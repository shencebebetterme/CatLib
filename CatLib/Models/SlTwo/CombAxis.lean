/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:21:14 +08:00
-/
module

public import CatLib.Models.SlTwo.CombTrace
public import CatLib.RepresentationTheory.GenericRotationAxis

/-! # The generic rotation criterion for limit tensors
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Comb
open Module

variable {g m : ℕ} {α : Type*}

/-- Nontriviality of the free word and symmetry of the limit tensors
supply the kernel condition in the rank argument. It suffices to bound
the space of their axis pairings by the vacuum path count. -/
theorem DetectsPeriodicKernel.of_rotationAxis
    (e : (CombIndex g → ℤ) → Fin (m+m+1) → RotationTensor α m)
    (u : List (BandedFamily (CombIndex g) (Fin (m+m+1)) × Module.End ℂ (RotationTensor α m)))
    {γ : FreeGroup α} (hne : γ ≠ 1)
    (hw : (u.map Prod.snd).prod = rotationAction α m γ)
    (hs : ∀ σ l (π : Equiv.Perm (Fin m ⊕ Fin m)) o, e σ l (o ∘ π) = e σ l o)
    (w b : ℕ)
    (hv : ∀ n : ℕ, ∃ D : Submodule ℂ (RatFunc (RotationField α)), FiniteDimensional ℂ D ∧
      finrank ℂ D ≤ ∑ a : Fin g → Fin (n+1), petalMultiplicity (2*g*n) (fun i => (a i : ℕ)) 0 ∧
      ∀ σ : CombIndex g → ℤ, IsInterior (m+m) (2*g*n+2) w σ →
        (∀ i, σ (.inl i) + b ≤ (n : ℤ)) → ∀ l, rotationAxis (α := α) m γ (e σ l) ∈ D) :
    DetectsPeriodicKernel (W := RotationTensor α m) (V := RatFunc (RotationField α))
      (rotationAxis (α := α) m γ) e (u.map Prod.snd).prod w b := by
  refine ⟨?_,hv⟩
  intro N hN s y hy hk ha
  rw [hw] at hk
  refine rotationAxis_detects (α := α) (γ := γ) (m := m) hne hN s y ?_ hk ha
  intro π o
  clear hk ha
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    exact hs _ _ _ _
  | zero => rfl
  | add y z _ _ h h' => exact congrArg₂ (· + ·) h h'
  | smul a y _ h => exact congrArg (a • ·) h

end CatLib.SlTwo.Comb
