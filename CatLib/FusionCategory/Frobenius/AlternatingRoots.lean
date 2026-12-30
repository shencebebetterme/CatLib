/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:55:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerCharacters

/-! # Comparing the two terms of an alternating trace

In different coefficient realizations even the underlying vector spaces
may be different. Equal positive moments determine a virtual spectrum.
Separation of the two terms, or a known comparison of either one, then
gives actual equalities of characteristic polynomials.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Polynomial Module

variable {A B C D : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]

theorem zero_not_root {T : End ℂ A} (h : IsUnit T) : 0 ∉ T.charpoly.roots := by
  rw [mem_roots T.charpoly_monic.ne_zero,← T.hasEigenvalue_iff_isRoot_charpoly,
    End.hasEigenvalue_iff,End.eigenspace_zero, (LinearMap.isUnit_iff_ker_eq_bot T).mp h]
  exact not_not.mpr rfl

theorem charpoly_of_roots {T : End ℂ A} {U : End ℂ B}
    (h : T.charpoly.roots = U.charpoly.roots) : T.charpoly = U.charpoly := by
  rw [(IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic,
    (IsAlgClosed.splits U.charpoly).eq_prod_roots_of_monic U.charpoly_monic,h]

theorem dimension_of_charpoly {T : End ℂ A} {U : End ℂ B}
    (h : T.charpoly = U.charpoly) : finrank ℂ A = finrank ℂ B := by
  rw [← LinearMap.charpoly_natDegree T,h,LinearMap.charpoly_natDegree]

theorem alternating_roots {S : End ℂ A} {T : End ℂ B} {U : End ℂ C} {V : End ℂ D}
    (s : IsUnit S) (t : IsUnit T) (u : IsUnit U) (v : IsUnit V)
    (h : ∀ n : ℕ, 0 < n → LinearMap.trace ℂ _ (S^n) - LinearMap.trace ℂ _ (T^n) =
      LinearMap.trace ℂ _ (U^n) - LinearMap.trace ℂ _ (V^n)) :
    S.charpoly.roots + V.charpoly.roots = U.charpoly.roots + T.charpoly.roots := by
  apply multiset_of_powers
  · simp [zero_not_root s,zero_not_root v]
  · simp [zero_not_root u,zero_not_root t]
  intro n hn
  simp only [Multiset.map_add,Multiset.sum_add,← power_trace_roots]
  linear_combination h n hn

theorem separate_roots {S : End ℂ A} {T : End ℂ B} {U : End ℂ C} {V : End ℂ D}
    (e : S.charpoly.roots + V.charpoly.roots = U.charpoly.roots + T.charpoly.roots)
    (P : ℂ → Prop) (s : ∀ z ∈ S.charpoly.roots, P z) (t : ∀ z ∈ T.charpoly.roots, ¬P z)
    (u : ∀ z ∈ U.charpoly.roots, P z) (v : ∀ z ∈ V.charpoly.roots, ¬P z) :
    S.charpoly = U.charpoly ∧ T.charpoly = V.charpoly := by
  classical
  have a := congrArg (Multiset.filter P) e
  rw [Multiset.filter_add,Multiset.filter_add,Multiset.filter_eq_self.mpr s,
    Multiset.filter_eq_self.mpr u,Multiset.filter_eq_nil.mpr t,
    Multiset.filter_eq_nil.mpr v,add_zero,add_zero] at a
  rw [a] at e
  exact ⟨charpoly_of_roots a,charpoly_of_roots (add_left_cancel e).symm⟩

end CatLib.Frobenius.External.Companion
