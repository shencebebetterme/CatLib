/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:32:50 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Simple

/-! # Detecting finite length

An additive measure ℓ : A → ℕ detecting nonzero objects allows induction
on ℓ(X). A faithful exact functor F : A ⥤ B to a finite abelian category
supplies such a measure by taking the composition length of F(X).
-/

@[expose] public section
noncomputable section
namespace CatLib.HasFiniteLength
open CategoryTheory Limits

variable {A : Type*} [Category* A] [Abelian A]

/-- An additive natural-number measure which detects nonzero objects bounds the
length of a composition series in any abelian category. -/
theorem of_measure (L : A → ℕ) (hpos : ∀ X, ¬ IsZero X → 0 < L X)
    (hadd : ∀ (S : ShortComplex A), S.ShortExact → L S.X₂ = L S.X₁ + L S.X₃)
    (X : A) : HasFiniteLength X := by
  classical
  have split_length {P Q : A} (p : P ⟶ Q) [Epi p] : L P = L (kernel p) + L Q :=
    hadd (ShortComplex.mk _ _ (kernel.condition p)) { exact := ShortComplex.exact_kernel p }
  generalize hn : L X = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hzero : IsZero X
    · exact ⟨.zero hzero⟩
    let Q (m : ℕ) := ∃ (Y : A) (p : X ⟶ Y), Epi p ∧ ¬ IsZero Y ∧ L Y = m
    have hex : ∃ m, Q m := ⟨L X, X, 𝟙 X, inferInstance, hzero, rfl⟩
    obtain ⟨Y, p, hp, hY, hm⟩ := Nat.find_spec hex
    have simple : Simple Y := simple_of_cosimple Y fun {Z} f _ => by
      constructor
      · intro hi hf
        exact hY (IsZero.of_mono_eq_zero f hf)
      · intro hf
        have hz : ¬ IsZero Z := fun h => hf (h.eq_zero_of_tgt f)
        have hmin : Nat.find hex ≤ L Z := Nat.find_min' hex ⟨Z, p ≫ f, inferInstance, hz, rfl⟩
        have hlen := split_length f
        have hk : IsZero (kernel f) := by
          by_contra hnz
          have := hpos _ hnz
          omega
        have : Mono f := (Preadditive.mono_iff_isZero_kernel f).mpr hk
        exact isIso_of_mono_of_epi f
    have hlt : L (kernel p) < n := by
      have := split_length p
      have := hpos Y hY
      omega
    obtain ⟨s⟩ := ih _ hlt (kernel p) rfl
    exact ⟨.snoc (ShortComplex.mk _ _ (kernel.condition p))
      { exact := ShortComplex.exact_kernel p } simple s⟩

/-- A faithful exact functor to a locally finite abelian category detects finite length. -/
theorem of_faithful_exact (k : Type*) [Field k] {B : Type*} [Category* B]
    [Abelian B] [Linear k B] [LocallyFinite k B] (F : A ⥤ B) [F.Additive]
    [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (X : A) :
    HasFiniteLength X := by
  classical
  let s (Y : A) := (LocallyFinite.finite_length (k := k) (F.obj Y)).some
  apply of_measure (fun Y => (s Y).length) _ _ X
  · intro Y hY
    have hFY : ¬ IsZero (F.obj Y) := by
      intro h
      apply hY
      rw [IsZero.iff_id_eq_zero]
      apply F.map_injective
      simpa using (IsZero.iff_id_eq_zero _).mp h
    have positive {Z : B} (t : ObjectCompositionSeries Z) (hz : ¬ IsZero Z) : 0 < t.length := by
      cases t with
      | zero h => exact (hz h).elim
      | snoc S _ _ prev => simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]
    exact positive (s Y) hFY
  · intro S hS
    exact congrArg Multiset.card
      (ObjectCompositionSeries.factors_shortExact k (S.map F) (hS.map_of_exact F)
        (s S.X₁) (s S.X₂) (s S.X₃)) |>.trans (Multiset.card_add _ _)

end CatLib.HasFiniteLength

namespace CatLib
open CategoryTheory Limits

/-- The first assertion of EGNO 1.10.1 holds with any locally finite target. -/
theorem LocallyFinite.of_faithful_exact (k : Type*) [Field k] {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [LocallyFinite k D] (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Faithful]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : LocallyFinite k C where
  hom_finite _ _ := FiniteDimensional.of_injective (F.mapLinearMap k) F.map_injective
  finite_length := HasFiniteLength.of_faithful_exact k F

end CatLib
