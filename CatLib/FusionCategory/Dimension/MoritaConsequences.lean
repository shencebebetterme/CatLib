/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:56:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.MoritaCriterion
public import CatLib.FusionCategory.Dimension.MoritaIntegrality

/-! # Morita invariance for fusion categories

The center criterion supplies symmetry and transitivity over an algebraically
closed field of characteristic zero. The dimension argument for weak integrality
works over any algebraically closed field.
-/

@[expose] public section

namespace CatLib.AreCategoricallyMoritaEquivalent
open CategoryTheory
universe u v w u' v' w'
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {D : Type u'} [Category.{v'} D] [FusionCategory k D]

/-- EGNO 9.6.11. The common global FP dimension is an integer on both sides
as soon as it is integral on the source side. -/
theorem weaklyIntegral (e : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    (h : IsWeaklyIntegralFusion (C := C) k) : IsWeaklyIntegralFusion (C := D) k := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, e.globalFPDim.symm.trans hn⟩

variable [CharZero k]

/-- EGNO 7.12.18 for fusion categories. Reversing the center equivalence
gives a Morita witness in the opposite direction. -/
theorem symm (e : AreCategoricallyMoritaEquivalent.{w,v} k C D) :
    AreCategoricallyMoritaEquivalent.{max u' v',v'} k D C := by
  obtain ⟨E⟩ := e.equivalentCenters.nonempty_linearBraidedEquivalence
  exact E.moritaOfCenters

/-- EGNO 7.12.18 for fusion categories. Compose the equivalences on centers,
then reconstruct a module category from the composite. -/
theorem trans {B : Type*} [Category* B] [FusionCategory k B]
    (e : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    (f : AreCategoricallyMoritaEquivalent.{w',v'} k D B) :
    AreCategoricallyMoritaEquivalent.{max u v,v} k C B := by
  obtain ⟨E⟩ := e.equivalentCenters.nonempty_linearBraidedEquivalence
  obtain ⟨F⟩ := f.equivalentCenters.nonempty_linearBraidedEquivalence
  exact (E.trans F).symm.moritaOfCenters

end CatLib.AreCategoricallyMoritaEquivalent

namespace CatLib.AreCategoricallyMoritaEquivalent
open CategoryTheory
universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type u} [Category.{v} C] [Category.{v} D] [FusionCategory k C] [FusionCategory k D]

/-- EGNO 9.8.4, Morita closure. Keep the same nilpotent representative. -/
theorem weaklyGroupTheoretical (e : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    (h : IsWeaklyGroupTheoreticalFusion k C) : IsWeaklyGroupTheoreticalFusion k D := by
  obtain ⟨P, nil, z⟩ := h
  obtain ⟨E⟩ := z.nonempty_linearBraidedEquivalence
  exact ⟨P, nil, (e.symm.trans E.symm.moritaOfCenters).equivalentCenters⟩

/-- EGNO 9.8.5, Morita closure. The cyclic tower on the witness is unchanged. -/
theorem solvable (e : AreCategoricallyMoritaEquivalent.{w,v} k C D)
    (h : IsSolvableFusion k C) : IsSolvableFusion k D := by
  obtain ⟨P, tower, z⟩ := h
  obtain ⟨E⟩ := z.nonempty_linearBraidedEquivalence
  exact ⟨P, tower, (e.symm.trans E.symm.moritaOfCenters).equivalentCenters⟩

end CatLib.AreCategoricallyMoritaEquivalent
