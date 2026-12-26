/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 21:36:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Compatible
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion

/-! # Recognizing finite abelian categories from simple representatives

A finite list of projective presentations of the simples yields a single
projective separator. The minimality argument in the separator criterion
then supplies the covers required by `FiniteAbelianCategory`.
-/

@[expose] public section
namespace CatLib

open CategoryTheory CategoryTheory.Limits
universe w u v

variable {C : Type u} [Category.{v} C]

/-- A finite family may have repeated entries or more than one representative
of a given class. -/
theorem SimpleClass.finite_of_representatives [HasZeroMorphisms C]
    (h : ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    Finite (SimpleClass C) := by
  obtain ⟨n, S, hs, hall⟩ := h
  refine Finite.of_surjective (fun i => @of C _ _ (S i) (hs i)) fun a => ?_
  obtain ⟨i, hi⟩ := hall a.rep inferInstance
  have := hs i
  exact ⟨i, (SimpleClass.of_eq_iff.mpr (Nonempty.map Iso.symm hi)).trans a.of_rep⟩

/-- Produce projective covers from arbitrary projective presentations. -/
theorem FiniteAbelianCategory.ofEnoughProjectives (k : Type w) [Field k]
    [Abelian C] [Linear k C] [LocallyFinite k C] [EnoughProjectives C]
    [Finite (SimpleClass C)] : FiniteAbelianCategory k C := by
  obtain ⟨G, proj, sep⟩ := LocallyFinite.exists_projective_separator (C := C) k
  exact .ofProjectiveSeparator k G sep

/-- For a fixed enrichment one can recognize finite abelianness without
choosing an abelian structure separately. -/
theorem AdmitsLocallyFinite.finite_of_representatives {k : Type w} [Field k]
    [Preadditive C] [Linear k C] (h : AdmitsLocallyFinite k C) (proj : EnoughProjectives C)
    (reps : ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    AdmitsFiniteAbelian k C := by
  let := abelianOfPreadditive _ h.abelian
  let := h.laws
  have := SimpleClass.finite_of_representatives reps
  let : FiniteAbelianCategory k C := .ofEnoughProjectives k
  exact .ofExisting k

/-- The empty stage at the bottom of a composition series supplies a zero
object, even when the ambient category is only preadditive. -/
theorem HasFiniteLength.hasZeroObject [HasZeroMorphisms C] {X : C}
    (h : HasFiniteLength X) : HasZeroObject C := by
  obtain ⟨s⟩ := h
  induction s with
  | zero hz => exact ⟨⟨_, hz⟩⟩
  | snoc _ _ _ _ ih => exact ih

/-- Adjoin a simple summand without assuming an abelian ambient category. -/
theorem HasFiniteLength.snoc_of_splitting [Preadditive C] {S : ShortComplex C}
    (h : HasFiniteLength S.X₁) (s : S.Splitting) (hs : Simple S.X₃) :
    HasFiniteLength S.X₂ :=
  let := h.hasZeroObject
  h.snoc s.shortExact hs

end CatLib
