/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Morphisms between semisimple objects.
-/
public import CatLib.CategoryTheory.Semisimple.SimpleFamilies
public import CatLib.TensorCategory.Existence
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
open CatLib
/-! # Morphisms between semisimple objects -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- Between direct sums `A` and `B` of finitely many simple objects, if there is a nonzero
morphism `A ⟶ B` then there is a nonzero morphism `B ⟶ A`. -/
theorem _root_.CatLib.HasSimpleBiproduct.exists_ne_zero_symm {A B : C}
    (hA : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (A ≅ b.pt))
    (hB : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (B ≅ b.pt))
    {f : A ⟶ B} (hf : f ≠ 0) : ∃ g : B ⟶ A, g ≠ 0 := by
  obtain ⟨n, S, bA, hS, ⟨hbA⟩, ⟨eA⟩⟩ := hA
  obtain ⟨m, T, bB, hT, ⟨hbB⟩, ⟨eB⟩⟩ := hB
  let h : bA.pt ⟶ bB.pt := eA.inv ≫ f ≫ eB.hom
  have hh : ∃ i j, bA.ι i ≫ h ≫ bB.π j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hf
    have h0 : h = 0 := by
      have e1 : h = (𝟙 bA.pt ≫ h) ≫ 𝟙 bB.pt := by simp
      rw [e1, ← IsBilimit.total hbA, ← IsBilimit.total hbB]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.assoc (bA.ι i), ← Category.assoc (bA.ι i ≫ h), Category.assoc (bA.ι i),
        hcon i j, zero_comp, comp_zero]
    have h1 : f = eA.hom ≫ h ≫ eB.inv := by simp [h]
    rw [h1, h0, zero_comp, comp_zero]
  obtain ⟨i, j, hij⟩ := hh
  have := hS i
  have := hT j
  have hiso : IsIso (bA.ι i ≫ h ≫ bB.π j) := isIso_of_hom_simple hij
  refine ⟨eB.hom ≫ bB.π j ≫ inv (bA.ι i ≫ h ≫ bB.π j) ≫ bA.ι i ≫ eA.inv, fun hg => ?_⟩
  have h2 : bB.ι j ≫ eB.inv ≫ (eB.hom ≫ bB.π j ≫ inv (bA.ι i ≫ h ≫ bB.π j) ≫ bA.ι i ≫
      eA.inv) ≫ eA.hom ≫ bA.π i = inv (bA.ι i ≫ h ≫ bB.π j) := by
    simp
  rw [hg] at h2
  simp only [zero_comp, comp_zero] at h2
  apply id_nonzero (S i)
  rw [← IsIso.hom_inv_id (bA.ι i ≫ h ≫ bB.π j), ← h2, comp_zero]

end CatLib.TensorCategory
