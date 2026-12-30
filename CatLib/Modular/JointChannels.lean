/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:46:32 +08:00
-/
module

public import CatLib.Modular.RealizationUniverses

/-! # Prescribed matrices in a braided fusion category

For a chosen labelling we test the determinant, unit and diagonal, the
monodromy on each fusion space, the closed crossing on each simple and
the balancing equations. This suffices in arbitrary characteristic. The
ambient braided category is an input to the test.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe p q v
variable {k : Type v} [Field k] [IsAlgClosed k] {I : Type*} [Fintype I] [DecidableEq I]
    (u : I) (S : Matrix I I k) (T : I → k)

section Fixed
variable {C : Type*} [Category* C] [BraidedFusionCategory k C] (e : I ≃ SimpleClass C)

/-- The test for raw matrices in a fixed category with a fixed numbering.
The proof of nonvanishing lets us package the prescribed eigenvalues as units. -/
theorem matrices_iff_channels :
    (∃ r : RibbonStructure C, r.IsModular k ∧ e u = fusionUnitClass k ∧
      (∀ i j, r.sMatrix k (e i) (e j) = S i j) ∧ ∀ i, twistScalar k r (e i) = (T i)⁻¹) ↔
    IsUnit S ∧ ∃ nz : ∀ i, T i ≠ 0,
      RibbonMatrixConditions e u S (fun i => (Units.mk0 (T i) (nz i))⁻¹) := by
  constructor
  · rintro ⟨r, hm, hu, hs, ht⟩
    have nz (i : I) : T i ≠ 0 := by
      intro h
      apply (Vafa.twistUnit k r (e i)).ne_zero
      change twistScalar k r (e i) = 0
      rw [ht, h, inv_zero]
    refine ⟨?_, nz, RibbonMatrixConditions.of_entries r hu hs ?_⟩
    · rw [← show (r.sMatrix k).submatrix e e = S from Matrix.ext hs,
        Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact (r.isModular_iff_det_submatrix_ne_zero k e).mp hm
    · intro i
      rw [ht, Units.val_inv_eq_inv_val, Units.val_mk0]
  · rintro ⟨hu, nz, h⟩
    refine ⟨h.ribbon, ?_, h.unit, h.entries, fun i => ?_⟩
    · refine h.ribbon.isModular_of_scaled_sMatrix k e (a := 1) ?_ hu
      rw [one_smul]
      exact Matrix.ext h.entries
    · rw [h.twist, Units.val_inv_eq_inv_val, Units.val_mk0]

end Fixed

/-- Joint realizability reduces to finding a braided fusion category and a
numbering satisfying the channel tests. No ribbon structure is quantified
on the right. -/
theorem jointRealizable_iff_channels_in_universes [Small.{q} k] :
    JointRealizable u S T ↔ IsUnit S ∧ ∃ (nz : ∀ i, T i ≠ 0)
      (C : Type p) (_ : Category.{q} C) (_ : BraidedFusionCategory k C)
      (e : I ≃ SimpleClass C),
      RibbonMatrixConditions e u S (fun i => (Units.mk0 (T i) (nz i))⁻¹) := by
  constructor
  · intro H
    obtain ⟨C, c, b, r, e, hm, hu, hs, ht⟩ := JointRealizable.exists_in_universes.{p,q} H
    obtain ⟨a, n, h⟩ := (matrices_iff_channels u S T e).mp ⟨r, hm, hu, hs, ht⟩
    exact ⟨a, n, C, c, b, e, h⟩
  · rintro ⟨a, n, C, c, b, e, h⟩
    obtain ⟨r, hm, hu, hs, ht⟩ := (matrices_iff_channels u S T e).mpr ⟨a, n, h⟩
    exact JointRealizable.of_entries r e hm hu hs ht

/-- The channel criterion using the standard universes of realizability. -/
theorem jointRealizable_iff_channels :
    JointRealizable u S T ↔ IsUnit S ∧ ∃ (nz : ∀ i, T i ≠ 0)
      (C : Type (v + 1)) (_ : Category.{v} C) (_ : BraidedFusionCategory k C)
      (e : I ≃ SimpleClass C),
      RibbonMatrixConditions e u S (fun i => (Units.mk0 (T i) (nz i))⁻¹) :=
  jointRealizable_iff_channels_in_universes.{v+1,v} u S T

end CatLib.ModularDatum
