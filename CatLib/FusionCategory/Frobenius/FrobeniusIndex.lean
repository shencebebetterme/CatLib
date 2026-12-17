/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 09:54:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RestrictionIndex
public import CatLib.TensorCategory.Module.CanonicalDimensionInterpolation
public import CatLib.FusionCategory.Symmetric.Separability

/-! # Indices of connected Frobenius algebras (Theorem 12.1) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Limits MonoidalCategory MonObj RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {A B : C} [MonObj A] [MonObj B]

/-- A nonzero right ideal cannot be killed by a nondegenerate Frobenius form. -/
theorem form_nonzero_on_ideal (t : A ⟶ 𝟙_ C) [ExactPairing A A]
    (he : ε_ A A = μ[A] ≫ t) {I : RightModules A} {f : I ⟶ regular A} (hf : f ≠ 0) :
    f.f ≫ t ≠ 0 := by
  intro hz
  have z : f.f ▷ A ≫ ε_ A A = 0 := by
    have a : f.f ▷ A ≫ μ[A] = I.a ≫ f.f := f.h
    rw [he, ← Category.assoc, a, Category.assoc, hz, comp_zero]
  let : HasRightDual A := ⟨A⟩
  have e : tensorRightHomEquiv I.A A A (𝟙_ C) (f.f ▷ A ≫ ε_ A A) = f.f ≫ (λ_ A).inv :=
    tensorRightHomEquiv_whiskerRight_comp_evaluation (X := A) f.f
  rw [z] at e
  apply hf
  apply Monad.Algebra.Hom.ext
  change f.f = 0
  apply (cancel_mono (λ_ A).inv).mp
  rw [← e]
  simp [tensorRightHomEquiv]

/-- Connectedness and the Frobenius pairing suffice for simplicity, even
before semisimplicity of the right module category is known. -/
theorem simple_regular_of_connected_pairing (conn : Module.finrank ℂ (𝟙_ C ⟶ A) = 1)
    (t : A ⟶ 𝟙_ C) [ExactPairing A A] (he : ε_ A A = μ[A] ≫ t) :
    Simple (regular A) := by
  have dim := (regularEndLinearEquiv ℂ A).finrank_eq.trans conn
  constructor
  intro I f mono
  constructor
  · intro iso hz
    have z : IsZero (regular A) := (IsZero.iff_id_eq_zero _).mpr (by
      apply (cancel_epi f).mp
      rw [Category.comp_id, hz, zero_comp])
    let : Subsingleton (regular A ⟶ regular A) := ⟨z.eq_of_tgt⟩
    exact Nat.zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans dim)
  intro hf
  let := FusionCategory.simpleUnit (C := C) ℂ
  let : Epi (f.f ≫ t) := epi_of_nonzero_to_simple (form_nonzero_on_ideal t he hf)
  let := FusionCategory.projective ℂ (𝟙_ C)
  let i := Projective.factorThru (𝟙 (𝟙_ C)) (f.f ≫ t)
  have ni : i ≠ 0 := by
    have e : i ≫ f.f ≫ t = 𝟙 _ := Projective.factorThru_comp _ _
    intro hi
    exact id_nonzero (𝟙_ C) (by rw [← e, hi, zero_comp])
  let g := (regularHomLinearEquiv ℂ A I).symm i
  have ng : g ≫ f ≠ 0 := by
    intro h
    have h' : g = 0 := (cancel_mono f).mp (by rw [h, zero_comp])
    exact ni ((regularHomLinearEquiv ℂ A I).symm.injective (h'.trans (map_zero _).symm))
  let : IsIso (g ≫ f) := isIso_of_finrank_one_end ℂ dim ng
  let : Epi f := epi_of_epi g f
  exact isIso_of_mono_of_epi f

theorem simple_regular_of_connected_frobenius [ComonObj A]
    (conn : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (frob : IsFrobeniusAlgebraObject A) :
    Simple (regular A) := by
  let := CanonicalAlgebra.frobeniusPairing frob
  exact simple_regular_of_connected_pairing conn (ComonObj.counit (X := A)) rfl

variable [ComonObj A] [ComonObj B]

/-- The index is a totally nonnegative algebraic integer equal to its house. -/
theorem frobenius_index_spectrum (f : B ⟶ A) [IsMonHom f]
    (a : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (b : Module.finrank ℂ (𝟙_ C ⟶ B) = 1)
    (ha : IsFrobeniusAlgebraObject A) (hb : IsFrobeniusAlgebraObject B) :
    IndexSpectrum (fusionFPDim ℂ A / fusionFPDim ℂ B) := by
  let := simple_regular_of_connected_frobenius a ha
  let := simple_regular_of_connected_frobenius b hb
  exact RestrictionIndex.spectrum f

/-- Theorem 12.1, the index restriction. No unitarity or pivotality is assumed. -/
theorem theorem12_1 (f : B ⟶ A) [IsMonHom f]
    (a : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (b : Module.finrank ℂ (𝟙_ C ⟶ B) = 1)
    (ha : IsFrobeniusAlgebraObject A) (hb : IsFrobeniusAlgebraObject B) :
    let q := fusionFPDim ℂ A / fusionFPDim ℂ B
    (∃ n : ℕ, 3 ≤ n ∧ q = 4 * Real.cos (Real.pi / n) ^ 2) ∨ 4 ≤ q := by
  intro q
  exact (lt_or_ge q 4).imp_left (frobenius_index_spectrum f a b ha hb).jones

end CatLib.Frobenius
