/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Retract

@[expose] public section
/-! # Semisimple abelian categories are split -/

namespace CategoryTheory.Semisimple

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism out of the point of a bilimit bicone is zero as soon as its restrictions to all
summands are zero. -/
theorem eq_zero_of_bicone_ι_comp {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit)
    {Y : C} (f : b.pt ⟶ Y) (h : ∀ i, b.ι i ≫ f = 0) : f = 0 :=
  hb.isColimit.hom_ext fun ⟨i⟩ => by simpa using h i

omit [Abelian C] in
/-- A coproduct of a family of projective objects is projective. -/
theorem projective_of_cofan {ι : Type w} {S : ι → C} {c : Cofan S} (hc : IsColimit c)
    (hS : ∀ i, Projective (S i)) : Projective c.pt where
  factors {E Y} f e _ := by
    have hfac : ∀ i, ∃ g : S i ⟶ E, g ≫ e = c.inj i ≫ f := fun i =>
      ⟨@Projective.factorThru _ _ _ _ _ (hS i) (c.inj i ≫ f) e _,
        @Projective.factorThru_comp _ _ _ _ _ (hS i) (c.inj i ≫ f) e _⟩
    choose g hg using hfac
    refine ⟨Cofan.IsColimit.desc hc g, Cofan.IsColimit.hom_ext hc _ _ fun i => ?_⟩
    rw [← Category.assoc, Cofan.IsColimit.fac, hg i]

/-- The point of a bilimit bicone over a finite family of projective objects is projective. -/
theorem projective_of_bicone {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit)
    (hS : ∀ i, Projective (S i)) : Projective b.pt :=
  projective_of_cofan (c := b.toCocone) hb.isColimit hS

/-- An epimorphism from a direct sum of simple objects onto a simple object has a section: by
Schur's lemma it restricts to an isomorphism on one of the simple summands. -/
theorem exists_section_of_epi_simple {X Z : C}
    (hX : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    [Simple Z] (p : X ⟶ Z) [Epi p] : ∃ s : Z ⟶ X, s ≫ p = 𝟙 Z := by
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hX
  have hne : ∃ i, c.ι i ≫ e.inv ≫ p ≠ 0 := by
    by_contra hcon
    have h0 : e.inv ≫ p = 0 :=
      eq_zero_of_bicone_ι_comp c hc _ fun i => not_not.mp fun hi => hcon ⟨i, hi⟩
    have h1 : p = 0 := by
      rw [← cancel_epi e.inv, h0, comp_zero]
    have : Epi (0 : X ⟶ Z) := h1 ▸ ‹Epi p›
    exact Simple.not_isZero Z (IsZero.of_epi_zero X Z)
  obtain ⟨i, hi⟩ := hne
  have := hS i
  have : IsIso (c.ι i ≫ e.inv ≫ p) := isIso_of_hom_simple hi
  exact ⟨inv (c.ι i ≫ e.inv ≫ p) ≫ c.ι i ≫ e.inv, by simp⟩

variable (hC : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
  (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))

include hC

/-- Every simple object of a semisimple abelian category is projective. -/
theorem projective_of_simple (X : C) [Simple X] : Projective X where
  factors {E Y} f e _ := by
    obtain ⟨s, hs⟩ := exists_section_of_epi_simple (hC (pullback e f)) (pullback.snd e f)
    refine ⟨s ≫ pullback.fst e f, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-- Every object of a semisimple abelian category is projective. -/
theorem projective_of_isSemisimple (X : C) : Projective X := by
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hC X
  have hP : ∀ i, Projective (S i) := fun i => by
    have := hS i
    exact projective_of_simple hC (S i)
  exact Projective.of_iso e.symm (projective_of_bicone c hc hP)

end CategoryTheory.Semisimple
