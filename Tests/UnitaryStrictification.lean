/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:00:15 +08:00
-/
module

import CatLib.FusionCategory.Unitarity.StrictModular
import CatLib.Models.SlTwo.SU2

/-! # Dagger and trace tests for strict unitary models -/

open CategoryTheory MonoidalCategory CatLib
noncomputable section

example {C : Type*} [Category* C] [FusionCategory ℂ C] (p : PivotalStructure C)
    (h : ∀ i : SimpleClass C, ∃ r : ℝ, 0 < r ∧ p.rightTrace (𝟙 i.rep) = (r : ℂ) • 𝟙 (𝟙_ C)) :
    ∃ _ : DaggerCategory C, ∀ (X Y : C) (f : X ⟶ Y), f ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ p.rightTrace (f ≫ dagger f) = (r : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨d, hd⟩ := p.exists_positivePairing_iff.mpr h
  exact ⟨d, fun X Y => (hd X Y).2⟩

universe u v

example (C : Type u) [Category.{v} C] [UnitaryFusionCategory C] :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : UnitaryFusionCategory D)
      (_ : Bicategory.Strict (MonoidalSingleObj D)) (E : D ≌ C) (_ : E.functor.Monoidal),
      TensorCategory.IsUnitaryMonoidalEquivalence E.functor := by
  obtain ⟨_, _, _, D, cat, ufc, st, E, _, mon, _, _, h, _⟩ :=
    Strictification.exists_strict_spherical_model C
  exact ⟨D, cat, ufc, st, E.symm, mon, h⟩

open CatLib.SlTwo

/-- The Hilbert realization of SU(2) at every level admits strict unitary
braided evaluation preserving the original Casimir twist. -/
example (k : ℕ) :
    ∃ (D : Type 1) (_ : Category.{0} D) (N : UnitaryModularTensorCategory D)
      (_ : Bicategory.Strict (MonoidalSingleObj D))
      (E : D ≌ SU2.Hilbert k) (_ : E.functor.Braided),
      TensorCategory.IsUnitaryMonoidalEquivalence E.functor ∧
      TensorCategory.PreservesTwist E.functor N.ribbon.θ (SU2.unitaryModular k).ribbon.θ := by
  obtain ⟨D, cat, n, st, E, b, _, hu, ht, _⟩ :=
    Strictification.exists_strict_modular_model (SU2.Hilbert k)
  exact ⟨D, cat, n, st, E, b, hu, ht⟩
