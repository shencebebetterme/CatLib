/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.Compatible
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Simples and fully faithful functors

Triviality of idempotents is preserved and reflected by a fully faithful
functor preserving zero morphisms. On a finite sum of simple objects this
recognizes simplicity over any field, without dimension calculations.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits
namespace CatLib

variable {C D : Type*} [Category* C] [Category* D]

/-- A non-zero object of a semisimple category without non-trivial idempotents is simple. -/
theorem HasSimpleBiproduct.simple_of_idempotents [Preadditive C] {X : C}
    (d : HasSimpleBiproduct X) (h0 : 𝟙 X ≠ 0)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Simple X := by
  obtain ⟨n, f, b, hf, ⟨hb⟩, ⟨φ⟩⟩ := d
  have := hf
  obtain ⟨j, hj⟩ : ∃ j, φ.hom ≫ b.π j ≠ 0 := by
    by_contra! hall
    refine h0 ?_
    have hφ : φ.hom = 0 := by
      rw [← Category.comp_id φ.hom, ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hall i, zero_comp]
    rw [← φ.hom_inv_id, hφ, zero_comp]
  let p : X ⟶ f j := φ.hom ≫ b.π j
  let i : f j ⟶ X := b.ι j ≫ φ.inv
  have hip : i ≫ p = 𝟙 (f j) := by simp [i, p]
  rcases h (p ≫ i) (by rw [Category.assoc, reassoc_of% hip]) with he | he
  · exact absurd
      (show p = 0 by rw [← Category.comp_id p, ← hip, ← Category.assoc, he, zero_comp]) hj
  · exact Simple.of_iso (⟨p, i, he, hip⟩ : X ≅ f j)

/-- A simple object of an abelian category has no proper nonzero idempotent. -/
theorem idempotent_of_simple [Abelian C] (X : C) [Simple X] (e : X ⟶ X) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 X := by
  by_cases h : e = 0
  · exact Or.inl h
  · have := isIso_of_hom_simple h
    exact Or.inr ((cancel_epi e).1 (he.trans (Category.comp_id e).symm))

/-- A fully faithful functor preserves a simple object when the image
is a finite direct sum of simples. -/
theorem HasSimpleBiproduct.simple_obj_of_full [Abelian C] [Preadditive D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    {X : C} [Simple X] (d : HasSimpleBiproduct (F.obj X)) : Simple (F.obj X) := by
  apply d.simple_of_idempotents
  · intro h
    exact id_nonzero X (F.map_injective (by rw [F.map_id, F.map_zero, h]))
  · intro e he
    have hp : F.preimage e ≫ F.preimage e = F.preimage e :=
      F.map_injective (by rw [F.map_comp, F.map_preimage, he])
    rcases idempotent_of_simple _ _ hp with h | h
    · exact Or.inl (by simpa using congrArg F.map h)
    · exact Or.inr (by simpa using congrArg F.map h)

/-- A faithful functor reflects simplicity of a finite sum of simples
if its target is abelian. -/
theorem HasSimpleBiproduct.simple_of_obj [Preadditive C] [Abelian D]
    (F : C ⥤ D) [F.Faithful] [F.PreservesZeroMorphisms]
    {X : C} (d : HasSimpleBiproduct X) (h : Simple (F.obj X)) : Simple X := by
  apply d.simple_of_idempotents
  · intro hz
    exact id_nonzero (F.obj X) (by rw [← F.map_id, hz, F.map_zero])
  · intro e he
    rcases idempotent_of_simple _ (F.map e) (by rw [← F.map_comp, he]) with h | h
    · exact Or.inl (F.map_injective (by rw [F.map_zero, h]))
    · exact Or.inr (F.map_injective (by rw [F.map_id, h]))

end CatLib
