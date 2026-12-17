/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:52:39 +08:00
-/
module

public import CatLib.LieTheory.SolvableSeries
public import Mathlib.Algebra.Module.Submodule.Bilinear

/-! # Derived and central series in terms of iterated brackets -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- All balanced brackets of depth n, with arbitrary entries at the leaves. -/
def balancedLieBrackets (L : Type*) [LieRing L] : ℕ → Set L
  | 0 => Set.univ
  | n + 1 => Set.image2 (⁅·, ·⁆) (balancedLieBrackets L n) (balancedLieBrackets L n)

/-- The depth-n balanced brackets span the nth derived ideal. -/
theorem span_balancedLieBrackets (n : ℕ) :
    Submodule.span R (balancedLieBrackets L n) = (derivedSeries R L n).toSubmodule := by
  induction n with
  | zero => simp [balancedLieBrackets, derivedSeries]
  | succ n ih =>
    let bracket : L →ₗ[R] L →ₗ[R] L := LieModule.toEnd R L L |>.toLinearMap
    rw [balancedLieBrackets]
    change Submodule.span R (Set.image2 (fun a b => bracket a b) _ _) = _
    rw [← Submodule.map₂_span_span, ih, Submodule.map₂_eq_span_image2]
    simp only [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
    rfl

include R in
/-- Solvability is equivalent to the vanishing of all balanced brackets at some depth. -/
theorem solvable_iff_balancedLieBrackets : IsSolvable L ↔
    ∃ n, ∀ x ∈ balancedLieBrackets L n, x = 0 := by
  rw [isSolvable_iff R L]
  apply exists_congr
  intro n
  rw [← LieSubmodule.toSubmodule_eq_bot, ← span_balancedLieBrackets (R := R), Submodule.span_eq_bot]

/-- A chain down to zero with abelian successive quotients characterizes solvability.
The bracket-inclusion condition suffices even for a chain of linear subspaces. -/
theorem solvable_iff_bracket_filtration : IsSolvable L ↔
    ∃ (A : ℕ → Submodule R L) (n : ℕ), A 0 = ⊤ ∧ A n = ⊥ ∧
      Antitone A ∧ ∀ (j : ℕ) (x : L), x ∈ A j → ∀ y ∈ A j, ⁅x, y⁆ ∈ A (j + 1) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (isSolvable_iff R L).mp h
    refine ⟨fun j => (derivedSeries R L j).toSubmodule, n, rfl, by change (derivedSeries R L n).toSubmodule = ⊥; rw [hn]; rfl,
      fun _ _ hab => derivedSeriesOfIdeal_antitone _ hab, fun j x hx y hy => ?_⟩
    change ⁅x, y⁆ ∈ derivedSeries R L (j + 1)
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
    exact LieSubmodule.lie_mem_lie hx hy
  · rintro ⟨A, n, h0, hn, _, step⟩
    apply (solvable_iff_balancedLieBrackets (R := R) (L := L)).mpr
    have h (j : ℕ) : balancedLieBrackets L j ⊆ A j := by
      induction j with
      | zero => rw [h0]; exact fun _ _ => Submodule.mem_top
      | succ j ih =>
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact step j _ (ih hx) _ (ih hy)
    exact ⟨n, fun x hx => show x ∈ (⊥ : Submodule R L) from hn ▸ h n hx⟩

/-- The upper central series detects nested brackets with an arbitrary sequence
of elements, with repetitions allowed. -/
theorem mem_ucs_iff_nested {V : Type*} [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    (N : LieSubmodule R L V) (n : ℕ) (v : V) : v ∈ N.ucs n ↔
    ∀ xs : List L, xs.length = n → xs.foldl (fun m x => ⁅x, m⁆) v ∈ N := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
    constructor
    · intro h xs hx
      cases xs with
      | nil => simp at hx
      | cons x xs => exact (ih _).mp (h x) xs (by simpa using hx)
    · intro h x
      exact (ih _).mpr fun xs hxs => h (x :: xs) (by simp [hxs])

include R in
/-- Nilpotence is equivalent to uniform vanishing of sufficiently long nested
brackets with arbitrary entries (Kirillov 5.26). -/
theorem nilpotent_iff_nested : LieRing.IsNilpotent L ↔ ∃ n, ∀ (v : L) (xs : List L),
    xs.length = n → xs.foldl (fun m x => ⁅x, m⁆) v = 0 := by
  rw [LieRing.IsNilpotent, LieModule.isNilpotent_iff R L L]
  apply exists_congr
  intro n
  rw [← le_bot_iff, ← LieSubmodule.ucs_eq_top_iff]
  constructor
  · intro h v
    exact (mem_ucs_iff_nested (⊥ : LieIdeal R L) n v).mp (h ▸ LieSubmodule.mem_top v)
  · intro h
    exact top_unique fun v _ => (mem_ucs_iff_nested (⊥ : LieIdeal R L) n v).mpr (h v)

/-- A descending central filtration down to zero characterizes nilpotence. -/
theorem nilpotent_iff_central_filtration : LieRing.IsNilpotent L ↔
    ∃ (A : ℕ → LieIdeal R L) (n : ℕ), A 0 = ⊤ ∧ A n = ⊥ ∧
      Antitone A ∧ ∀ j, ⁅(⊤ : LieIdeal R L), A j⁆ ≤ A (j + 1) := by
  rw [LieRing.IsNilpotent, LieModule.isNilpotent_iff R L L]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨lowerCentralSeries R L L, n, rfl, hn, antitone_lowerCentralSeries R L L, fun j => (lowerCentralSeries_succ (R := R) (L := L) (M := L) (k := j)).ge⟩
  · rintro ⟨A, n, h0, hn, _, step⟩
    have h (j : ℕ) : lowerCentralSeries R L L j ≤ A j := by
      induction j with
      | zero => rw [h0]; exact le_top
      | succ j ih => rw [lowerCentralSeries_succ]; exact (LieSubmodule.mono_lie_right _ ih).trans (step j)
    exact ⟨n, le_bot_iff.mp (hn ▸ h n)⟩

end CatLib.LieTheory
