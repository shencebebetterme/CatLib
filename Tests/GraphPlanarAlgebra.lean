/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:26:24 +08:00
-/
import CatLib.OperatorAlgebra.FiniteTrace.TracialState
import CatLib.OperatorAlgebra.Planar.Graph.Dimension

open CatLib CatLib.ShadedPlanar
open scoped Matrix

example {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {τ : A →ₗ[ℂ] ℂ} (h : τ.IsFaithfulTracialState) :
    ∃ (n : ℕ) (π : A →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ), Function.Injective π ∧ π 1 = 1 ∧
      (∀ x y, π (x * y) = π x * π y) ∧ ∀ x, π (star x) = (π x)ᴴ :=
  (FiniteTrace.isFaithfulTracialState_iff.mp h).2.2.exists_matrix_representation

example {P : Colour → Type*} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
    (O : Operations P) (δ : ℝ) (h : IsSubfactor O δ) (hfd : O.HasFiniteDepth)
    (c : Colour) (hc : Nontrivial (P c)) : Nonempty ((O.principalGraph h).1.Loop c) := by
  let : Module.Finite ℂ (P c) := h.finiteDimensional c
  exact (Nat.card_pos_iff.mp (Module.finrank_pos.trans_le (finrank_le_card_loops O δ h hfd c))).1
