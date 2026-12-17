/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # Simplicity of the tensor unit (§4.3.8(i)) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits

variable {C : Type*} [Category* C] [Abelian C]

variable (k : Type*) [Field k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual

include k in
/-- With EGNO left duals, each simple subobject `X` of the unit is also a quotient.
Dualizing its inclusion identifies `X ⊗ Xᘁ` as a nonzero quotient of `X`. -/
theorem MultiringCategory.exists_epi_of_simple_unit_subobject [MultiringCategory k C]
    {X : C} [Simple X] (i : X ⟶ 𝟙_ C) [mi : Mono i] : ∃ t : 𝟙_ C ⟶ X, Epi t := by
  let I := 𝟙_ C
  let S := ShortComplex.cokernelSequence i
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
    mi (inferInstanceAs (Epi (cokernel.π i)))
  have ht := MultiringCategory.exact_left (k := k) X _ (rightDual_shortExact k S hs)
  let u : Iᘁ ≅ I := rightDualIso (RightRigidCategory.rightDual I).exact exactPairingUnit
  let q := ((ρ_ X).inv ≫ (whiskerLeftIso X u).inv) ≫ X ◁ iᘁ
  have eq : Epi (X ◁ iᘁ) := ht.epi_g
  have eq' : Epi q := epi_comp _ _
  have ηnz := (exactPairing_maps_ne_zero X (Xᘁ) (id_nonzero X)).1
  have qnz : q ≠ 0 := by
    intro z
    have zeroT : IsZero (X ⊗ Xᘁ) := by
      rw [IsZero.iff_id_eq_zero]
      apply (cancel_epi q).1
      simp [z]
    exact ηnz (zeroT.eq_zero_of_tgt _)
  let := isIso_of_epi_of_nonzero qnz
  let t := η_ X (Xᘁ) ≫ inv q
  exact ⟨t, epi_of_nonzero_to_simple (fun ht =>
    ηnz ((cancel_mono (inv q)).1 (by simpa [t] using ht)))⟩

include k in
/-- EGNO 4.3.8(i). A ring category with EGNO left duals (mathlib right duals) has
simple unit. Surjectivity of the scalar map turns the nonzero endomorphism
factoring through a simple subobject into an isomorphism. -/
theorem RingCategory.simpleUnit [RingCategory k C] : Simple (𝟙_ C) := by
  let I := 𝟙_ C
  let scalars := RingCategory.unit_scalars (C := C) (k := k)
  have nz : ¬ IsZero I := fun z => one_ne_zero (α := k) (scalars.injective
    (by simp only [map_one, map_zero]; exact End.ext (z.eq_zero_of_src _)))
  obtain ⟨X, sx, i, mi⟩ := (LocallyFinite.finite_length (k := k) I).exists_simple_mono nz
  obtain ⟨t, ht⟩ := MultiringCategory.exists_epi_of_simple_unit_subobject k i
  have hn : t ≫ i ≠ 0 := by
    intro z
    exact Simple.not_isZero X (IsZero.of_epi_eq_zero t ((cancel_mono i).1 (by simpa using z)))
  obtain ⟨a, ha⟩ := scalars.surjective (End.of (t ≫ i))
  have na : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact hn (congrArg End.asHom ha.symm)
  have hunit : IsUnit (End.of (t ≫ i)) := ha ▸ (isUnit_iff_ne_zero.mpr na).map (algebraMap k (End I))
  let : IsIso (t ≫ i) := (isUnit_iff_isIso _).1 hunit
  let := epi_of_epi t i
  let := isIso_of_mono_of_epi i
  exact Simple.of_iso (asIso i).symm

end CatLib
