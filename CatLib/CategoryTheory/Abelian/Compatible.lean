/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:20:33 +08:00
-/
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-! # Existence of compatible finite linear structures

A preadditive category may come with its scalar action before we know that
it is abelian. Keep those operations fixed, including zero morphisms. Use
the usual local and finite abelian axioms on the resulting abelian category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
universe w v u

variable {C : Type u} [Category.{v} C]

section Semisimple

/-- A finite direct sum of simples, with the bilimit specified locally.
This works even if the ambient category lacks other biproducts. -/
def HasSimpleBiproduct [HasZeroMorphisms C] : ObjectProperty C := fun X =>
  ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

/-- Every object has a finite decomposition into simples. -/
class HasSimpleBiproducts (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : Prop where
  decompose (X : C) : HasSimpleBiproduct X

attribute [local instance] Abelian.hasFiniteBiproducts

theorem hasSimpleBiproduct_iff [Abelian C] (X : C) :
    HasSimpleBiproduct X ↔ IsFiniteSemisimple X := by
  constructor
  · rintro ⟨n, V, b, h, ⟨hb⟩, ⟨e⟩⟩
    exact ⟨n, V, h, ⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
  · rintro ⟨n, V, h, he⟩
    exact ⟨n, V, biproduct.bicone V, h, ⟨biproduct.isBilimit V⟩, he⟩

end Semisimple

/-- Use exactly the specified preadditive structure, including its zero morphisms. -/
abbrev abelianOfPreadditive (p : Preadditive C) (h : ∃ a : Abelian C, a.toPreadditive = p) : Abelian C where
  toPreadditive := p
  toIsNormalMonoCategory := by obtain ⟨a, rfl⟩ := h; exact a.toIsNormalMonoCategory
  toIsNormalEpiCategory := by obtain ⟨a, rfl⟩ := h; exact a.toIsNormalEpiCategory
  has_finite_products := h.choose.has_finite_products
  has_kernels := by obtain ⟨a, rfl⟩ := h; exact a.has_kernels
  has_cokernels := by obtain ⟨a, rfl⟩ := h; exact a.has_cokernels

/-- Existence of a locally finite abelian structure on given morphism spaces. -/
class AdmitsLocallyFinite (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [p : Preadditive C] [Linear k C] : Prop where
  abelian : ∃ a : Abelian C, a.toPreadditive = p
  laws : letI := abelianOfPreadditive p abelian; LocallyFinite k C

/-- Existence of a finite abelian structure on given morphism spaces. -/
class AdmitsFiniteAbelian (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [p : Preadditive C] [Linear k C] : Prop where
  abelian : ∃ a : Abelian C, a.toPreadditive = p
  laws : letI := abelianOfPreadditive p abelian; FiniteAbelianCategory k C

section Chosen
variable (k : Type w) [Field k] [Abelian C] [Linear k C]

theorem AdmitsLocallyFinite.ofExisting [h : LocallyFinite k C] :
    AdmitsLocallyFinite k C :=
  ⟨⟨inferInstance, rfl⟩, h⟩

theorem AdmitsFiniteAbelian.ofExisting [h : FiniteAbelianCategory k C] :
    AdmitsFiniteAbelian k C :=
  ⟨⟨inferInstance, rfl⟩, h⟩

end Chosen

variable {k : Type w} [Field k] [p : Preadditive C] [Linear k C]

instance AdmitsFiniteAbelian.toAdmitsLocallyFinite [h : AdmitsFiniteAbelian k C] :
    AdmitsLocallyFinite k C :=
  ⟨h.abelian, h.laws.toLocallyFinite⟩

namespace AdmitsLocallyFinite
variable [h : AdmitsLocallyFinite k C]

/-- The chosen abelian structure retains the given preadditive structure definitionally. -/
abbrev toAbelian (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [p : Preadditive C] [Linear k C] [h : AdmitsLocallyFinite k C] : Abelian C :=
  abelianOfPreadditive p h.abelian

include h

theorem finite_hom (X Y : C) : Module.Finite k (X ⟶ Y) := h.laws.hom_finite X Y

theorem hasFiniteLength (X : C) : HasFiniteLength X := h.laws.finite_length X

omit h in
theorem hasKernels (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [AdmitsLocallyFinite k C] :
    HasKernels C := (toAbelian k C).has_kernels

omit h in
theorem hasFiniteBiproducts (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [AdmitsLocallyFinite k C] :
    HasFiniteBiproducts C :=
  letI := toAbelian k C
  Abelian.hasFiniteBiproducts

end AdmitsLocallyFinite

namespace AdmitsFiniteAbelian

variable [h : AdmitsFiniteAbelian k C]
include h

theorem enoughProjectives : EnoughProjectives C := h.laws.toEnoughProjectives

theorem finite_simples : Finite (SimpleClass C) := h.laws.finite_simples

/-- Pick a list of representatives when a construction uses a `Fin` index. -/
theorem simple_representatives : ∃ (n : ℕ) (S : Fin n → C),
    (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  let := finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let e := (Fintype.equivFin (SimpleClass C)).symm
  refine ⟨_,fun i => (e i).rep,fun _ => inferInstance,fun X hX => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of X)
  exact ⟨i,⟨by change X ≅ (e i).rep; rw [hi]; exact (SimpleClass.repOfIso X).symm⟩⟩

end AdmitsFiniteAbelian
end CatLib
