/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:45:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.SymmetrizerOpposite
public import CatLib.CategoryTheory.Monoidal.TensorSymmetrizer
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Symmetric and exterior powers as quotients

EGNO 9.9.5 specifies a universal quotient, while the computational construction
uses the image of a projector. Adjacent transpositions generate the symmetric
group. Negating the crossing imposes the sign character instead of the trivial
one. The quotient argument works whenever the factorial is invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

namespace InvolutiveCrossing
variable {C : Type*} [Category* C] [Abelian C] {T : C ⥤ C} [T.Additive]
    (s : InvolutiveCrossing T) (V : C) (k : Type*) [Field k] [Linear k C]

/-- Every adjacent transposition acts trivially after projection to the image. -/
theorem adjacent_projection (n : ℕ) (hn : (n.factorial : k) ≠ 0)
    (g) (hg : s.Adjacent V n g) :
    g ≫ factorThruImage (s.projector V k n) = factorThruImage (s.projector V k n) := by
  apply (cancel_mono (image.ι (s.projector V k n))).mp
  rw [Category.assoc, image.fac, s.fixed_projector V k n hn g hg]

/-- A map descends uniquely to the image exactly when it respects the crossing. -/
theorem existsUnique_factor_iff (n : ℕ) (hn : (n.factorial : k) ≠ 0)
    {Y : C} (f : power T V n ⟶ Y) :
    (∃! u : image (s.projector V k n) ⟶ Y, factorThruImage (s.projector V k n) ≫ u = f) ↔
      ∀ g, s.Adjacent V n g → g ≫ f = f := by
  constructor
  · rintro ⟨u, rfl, -⟩ g hg
    rw [← Category.assoc, s.adjacent_projection V k n hn g hg]
  · intro hf
    have fac : factorThruImage (s.projector V k n) ≫ image.ι (s.projector V k n) ≫ f = f := by
      rw [← Category.assoc, image.fac, s.projector_comp V k n hn f hf]
    exact ⟨_, fac, fun u hu => (cancel_epi (factorThruImage _)).mp (hu.trans fac.symm)⟩

omit [Linear k C] [Field k] in
/-- Negating the crossing negates each adjacent transposition. -/
theorem adjacent_neg_iff {n : ℕ} {g : power T V n ⟶ power T V n} :
    s.neg.Adjacent V n g ↔ s.Adjacent V n (-g) := by
  constructor
  · intro h
    induction h with
    | head m => simpa only [neg, neg_neg] using (Adjacent.head (s := s) (V := V) m)
    | next _ ih => simpa only [Functor.map_neg] using Adjacent.next ih
  · suffices ∀ {m} {a : power T V m ⟶ power T V m},
        s.Adjacent V m a → s.neg.Adjacent V m (-a) by
      intro h
      simpa only [neg_neg] using this h
    intro m a h
    induction h with
    | head j => exact Adjacent.head j
    | next _ ih => simpa only [Functor.map_neg] using Adjacent.next ih

end InvolutiveCrossing

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C] [Linear k C]

/-- The image of the averaging projector on the left-associated tensor power. -/
def symmetricPower (X : C) (n : ℕ) : C := image (symmetrizer k X n)

/-- EGNO 9.9.5, the largest quotient carrying the trivial action. -/
theorem symmetricPower_quotient (X : C) (n : ℕ) (hn : (n.factorial : k) ≠ 0)
    {Y : C} (f : InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n ⟶ Y) :
    (∃! u : symmetricPower k X n ⟶ Y, factorThruImage (symmetrizer k X n) ≫ u = f) ↔
      ∀ g, (tensorCrossing X).Adjacent (𝟙_ C) n g → g ≫ f = f :=
  (tensorCrossing X).existsUnique_factor_iff (𝟙_ C) k n hn f

/-- EGNO 9.9.5, the largest quotient carrying the sign action. -/
theorem antisymmetrizer_quotient (X : C) (n : ℕ) (hn : (n.factorial : k) ≠ 0)
    {Y : C} (f : InvolutiveCrossing.power (tensorRight X) (𝟙_ C) n ⟶ Y) :
    (∃! u : image (antisymmetrizer k X n) ⟶ Y,
      factorThruImage (antisymmetrizer k X n) ≫ u = f) ↔
      ∀ g, (tensorCrossing X).Adjacent (𝟙_ C) n g → g ≫ f = -f := by
  rw [(tensorCrossing X).neg.existsUnique_factor_iff (𝟙_ C) k n hn f]
  simp only [InvolutiveCrossing.adjacent_neg_iff]
  constructor
  · intro h g hg
    have e := h (-g) (by simpa only [neg_neg] using hg)
    rwa [Preadditive.neg_comp, neg_eq_iff_eq_neg] at e
  · intro h g hg
    have e := h (-g) hg
    rwa [Preadditive.neg_comp, neg_inj] at e

end CatLib
