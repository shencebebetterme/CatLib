/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:53:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.JordanHolder

/-! # Finite-length objects decompose into indecomposables

A proper summand has strictly smaller composition length. This proves the
existence part of EGNO 1.5.7 without assumptions on Hom spaces.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

/-- Combine the decompositions of `Y` and `Z` into a decomposition of `X ≅ Y ⊞ Z`. -/
theorem exists_biproduct_of_biprod {X Y Z : C} (e : X ≅ Y ⊞ Z) (P : ObjectProperty C)
    (hY : ∃ (n : ℕ) (V : Fin n → C), (∀ i, P (V i)) ∧ Nonempty (Y ≅ ⨁ V))
    (hZ : ∃ (n : ℕ) (V : Fin n → C), (∀ i, P (V i)) ∧ Nonempty (Z ≅ ⨁ V)) :
    ∃ (n : ℕ) (V : Fin n → C), (∀ i, P (V i)) ∧ Nonempty (X ≅ ⨁ V) := by
  let A := pairFunction Y Z
  have h : ∀ j, ∃ (n : ℕ) (V : Fin n → C), (∀ i, P (V i)) ∧ Nonempty (A j ≅ ⨁ V) := by
    intro j
    cases j
    · exact hY
    · exact hZ
  choose n W hW t using h
  let V := fun p : Σ j, Fin (n j) => W p.1 p.2
  let u := Fintype.equivFin (Σ j, Fin (n j))
  let b := biprod.uniqueUpToIso Y Z
    ((Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit A))
  exact ⟨_, V ∘ u.symm, fun i => hW _ _, ⟨e ≪≫ b.symm ≪≫ biproduct.mapIso (fun j => (t j).some)
    ≪≫ biproductBiproductIso (fun j => Fin (n j)) W ≪≫
    biproduct.whiskerEquiv u (fun p => eqToIso (congrArg V (u.symm_apply_apply p)))⟩⟩

namespace ObjectCompositionSeries
variable {X Y : C} {s : ObjectCompositionSeries X} {i : Y ⟶ X}

/-- A stage of a composition series inherits a series of at most the original
length. Equality can hold only at the final stage. -/
theorem Contains.exists_series (h : s.Contains i) :
    ∃ t : ObjectCompositionSeries Y, t.length ≤ s.length ∧ (t.length = s.length → IsIso i) := by
  induction h with
  | top s i =>
    obtain ⟨t, ht⟩ := s.exists_of_iso (asIso i).symm
    exact ⟨t, by simp [length, ht], fun _ => inferInstance⟩
  | step T ex simple h ih =>
    obtain ⟨t, le, _⟩ := ih
    exact ⟨t, le.trans (by simp [length, factors]), fun eq =>
      False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le le)) (by simpa [length, factors] using eq))⟩

/-- A proper subobject `Y ↪ X` admits a composition series strictly shorter
than any given series of `X`. Refine the filtration containing just this subobject. -/
theorem exists_shorter_of_mono (s : ObjectCompositionSeries X) (i : Y ⟶ X) [Mono i]
    (hi : ¬ IsIso i) : ∃ t : ObjectCompositionSeries Y, t.length < s.length := by
  obtain ⟨u, hu⟩ := s.exists_containing (A := fun _ : Unit => Y) (fun _ => i)
    (fun _ _ _ => ⟨𝟙 Y, Category.id_comp _⟩)
  obtain ⟨t, le, top⟩ := (hu ()).exists_series
  have eq : s.length = u.length := congrArg Multiset.card (s.jordanHolder u)
  exact ⟨t, eq.symm ▸ lt_of_le_of_ne le (fun h => hi (top h))⟩

end ObjectCompositionSeries

/-- Existence in EGNO 1.5.7. Every finite-length object of an abelian category
admits a finite decomposition `X ≅ ⨁ V` into indecomposables. -/
theorem HasFiniteLength.exists_indecomposable_decomposition {X : C} (finite : HasFiniteLength X) :
    ∃ (n : ℕ) (V : Fin n → C), (∀ i, Indecomposable (V i)) ∧ Nonempty (X ≅ ⨁ V) := by
  obtain ⟨s⟩ := finite
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases z : IsZero X
    · let V : Fin 0 → C := Fin.elim0
      have h : IsZero (⨁ V) := by
        rw [IsZero.iff_id_eq_zero]
        exact biproduct.hom_ext _ _ fun i => i.elim0
      exact ⟨0, V, fun i => i.elim0, ⟨z.iso h⟩⟩
    by_cases h : ∀ Y Z, (X ≅ Y ⊞ Z) → IsZero Y ∨ IsZero Z
    · exact ⟨1, fun _ => X, fun _ => ⟨z, h⟩, ⟨(biproductUniqueIso (fun _ : Fin 1 => X)).symm⟩⟩
    push Not at h
    obtain ⟨Y, Z, e, hy, hz⟩ := h
    obtain ⟨a, ha⟩ := s.exists_shorter_of_mono (biprod.inl ≫ e.inv) (by
      intro iso
      apply hz
      exact IsZero.of_epi_eq_zero (e.hom ≫ biprod.snd)
        ((cancel_epi (biprod.inl ≫ e.inv)).1 (by simp)))
    obtain ⟨b, hb⟩ := s.exists_shorter_of_mono (biprod.inr ≫ e.inv) (by
      intro iso
      apply hy
      exact IsZero.of_epi_eq_zero (e.hom ≫ biprod.fst)
        ((cancel_epi (biprod.inr ≫ e.inv)).1 (by simp)))
    exact exists_biproduct_of_biprod e Indecomposable
      (ih _ (ha.trans_eq hn) a rfl) (ih _ (hb.trans_eq hn) b rfl)

end CatLib
