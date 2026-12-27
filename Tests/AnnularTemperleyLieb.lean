/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:32:27 +08:00
-/
import CatLib.TemperleyLieb.Annular.Classification.TwoLt
import CatLib.TemperleyLieb.Annular.Classification.RootOfUnity
import CatLib.TemperleyLieb.Annular.CellModule.Surjection

open CatLib.AnnularTL

universe u

example (n : ℕ) (V : ShadedRep.{u} (2 * Real.cos (Real.pi / n))) (h : V.IsIrreducible) :
    ∃! inv : Invariant, inv.IsValid ∧ V.HasInvariant inv :=
  ((irreducible_classification_by_positive_forms.{u, u} _).2.1 V h).2.2

example {δ : ℝ} (V : AffineHilbertRep.{u} δ) (h : V.IsIrreducible)
    {inv : Invariant} (hi : V.HasInvariant inv) :
    inv.IsValid ↔ ∃ W : ShadedRep.{u} δ, W.toDiagramRep = V := by
  rw [DiagramRep.exists_annular_iff]
  exact h.isValid_iff hi

example {δ : ℝ} (hd : 2 < δ) (V : ShadedRep.{u} δ)
    (hf : V.IsFiniteDimensional) (h : V.IsIrreducible) (k : ℕ+) (hk : V.HasLowestWeight k) :
    Module.finrank ℂ (V.space (.marked (k + 1))) = 2 * ((k : ℕ) + 1) :=
  (((irreducible_classification_of_two_lt.{u, u} δ hd).2.1 V hf h).1 k hk).2.2

example {δ : ℝ} (V : UnshadedRep.{u} δ) (hf : V.IsFiniteDimensional)
    (h : V.IsIrreducible) (k m : ℕ) (hk : V.HasLowestWeight k) (hm : k ≤ m) :
    ∃ (z : ℂˣ) (f : CellModule (2 * k) z (2 * m) →ₗ[ℂ] V.space m), Function.Surjective f := by
  obtain ⟨z, ξ, -, hall⟩ := exists_cellModule_surjection δ V hf h k hk
  obtain ⟨f, -, hs, -⟩ := hall m hm
  exact ⟨z, f, hs⟩
