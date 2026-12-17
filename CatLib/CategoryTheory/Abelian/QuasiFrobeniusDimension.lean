/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import CatLib.CategoryTheory.Abelian.SemisimpleLength

/-! # Finite projective dimension in a quasi-Frobenius category (§6.1.4) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] [EnoughProjectives C]
  (inj : ∀ P : C, Projective P → Injective P)
include inj

/-- An object of finite projective dimension is projective if every projective
is injective. The kernel of a projective presentation has smaller dimension,
and its injectivity splits the presentation. -/
theorem projective_of_finite_projective_dimension (n : ℕ) (X : C)
    (h : HasProjectiveDimensionLE X n) : Projective X := by
  induction n generalizing X with
  | zero => exact (projective_iff_hasProjectiveDimensionLE_zero X).mpr h
  | succ n ih =>
    let p := Projective.π X
    let : Epi p := inferInstanceAs (Epi (Projective.π X))
    let S := ShortComplex.kernelSequence p
    have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) (inferInstanceAs (Mono (kernel.ι p))) (inferInstanceAs (Epi p))
    have kp := ih S.X₁ ((hs.hasProjectiveDimensionLT_X₃_iff n (inferInstanceAs (Projective (Projective.over X)))).mp h)
    let := inj S.X₁ kp
    let sp := hs.splittingOfInjective
    let r : Retract X (Projective.over X) := ⟨sp.s, p, sp.s_g⟩
    exact r.projective

/-- In a quasi-Frobenius category every nonprojective object has infinite projective dimension. -/
theorem projectiveDimension_top_of_not_projective (X : C) (hn : ¬ Projective X) :
    projectiveDimension X = ⊤ := by
  by_contra htop
  obtain ⟨n, h⟩ := (projectiveDimension_ne_top_iff X).mp htop
  exact hn (projective_of_finite_projective_dimension inj n X h)

/-- If all objects have finite length, either every object is semisimple and
projective, or there is an object of infinite projective dimension. -/
theorem semisimple_or_infinite_projective_dimension (finite : ∀ X : C, HasFiniteLength X) :
    (∀ X : C, IsFiniteSemisimple X ∧ Projective X) ∨ ∃ X : C, projectiveDimension X = ⊤ := by
  by_cases h : ∀ X : C, Projective X
  · exact Or.inl fun X => ⟨semisimple_of_split_sequences (fun S hs _ => by
      let := h S.X₃
      exact ⟨hs.splittingOfProjective⟩) (finite X), h X⟩
  · obtain ⟨X, hx⟩ := Classical.not_forall.mp h
    exact Or.inr ⟨X, projectiveDimension_top_of_not_projective inj X hx⟩

end CatLib
