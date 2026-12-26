/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Additive monoidal functors out of a fusion category are faithful.
-/
public import Canon.Lemmas.TensorCat.LocallyFinite
public import Canon.Lemmas.TensorCat.SimpleUnit
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Schur

@[expose] public section
/-! # Monoidal functors out of a fusion category are faithful -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Simple

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasKernels C]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E]

/-- A morphism `g` from a simple object `S` to a direct sum of finitely many simple objects
is zero as soon as some functor `F` that preserves zero morphisms and does not send the
identity of `S` to zero sends `g` to zero: each component of `g` on a simple summand is zero
or invertible, and an invertible component would force `F.map (𝟙 S) = 0`. -/
theorem IsSemisimpleObject.eq_zero_of_map_eq_zero {S W : C} [Simple S]
    (hW : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (W ≅ b.pt))
    (F : C ⥤ E) [F.PreservesZeroMorphisms]
    (hS : F.map (𝟙 S) ≠ 0) (g : S ⟶ W) (hg : F.map g = 0) : g = 0 := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hW
  have hcomp : ∀ i, g ≫ e.hom ≫ b.π i = 0 := by
    intro i
    by_contra hne
    have := hT i
    have : IsIso (g ≫ e.hom ≫ b.π i) := isIso_of_hom_simple hne
    apply hS
    have h1 : 𝟙 S = g ≫ (e.hom ≫ b.π i) ≫ inv (g ≫ e.hom ≫ b.π i) := by
      simpa only [Category.assoc] using (IsIso.hom_inv_id (g ≫ e.hom ≫ b.π i)).symm
    rw [h1, F.map_comp, hg, zero_comp]
  have htot := IsBilimit.total hb
  calc g = g ≫ e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        rw [htot]
        simp
    _ = ∑ i, (g ≫ e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 0 := by
        simp only [hcomp, zero_comp, Finset.sum_const_zero]

end Simple

end TensorCat
