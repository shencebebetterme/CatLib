/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:06:02 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.NumberTheory.ComplexEmbeddings

/-! # Lifts of the automorphisms of the dimension field

The chosen lifts are used only on elements of the dimension field. Their
multiplicative compatibility is asserted only on that subfield.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory IntermediateField
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)

theorem dimensionField_card [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)] :
    Fintype.card G = Module.finrank ℚ K := by
  let := dimensionField_finite C
  let := dimensionField_isAbelianGalois C
  rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]

theorem exists_dimensionFieldLift (g : G) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : K, σ x = (g x : ℂ) := by
  let := dimensionField_finite C
  exact extend_complex_embedding K ((K).val.comp g.toAlgHom)

/-- A complex lift of a single field automorphism. -/
def dimensionFieldLift (g : G) : ℂ ≃ₐ[ℚ] ℂ := (exists_dimensionFieldLift C g).choose

theorem dimensionFieldLift_apply (g : G) (x : K) :
    dimensionFieldLift C g x = (g x : ℂ) := (exists_dimensionFieldLift C g).choose_spec x

theorem dimensionFieldLift_distinct : Function.Injective (fun g : G =>
    (dimensionFieldLift C g).toRingEquiv.toRatAlgEquiv.toAlgHom.comp (K).val) := by
  intro g h eq
  ext x
  exact (dimensionFieldLift_apply C g x).symm.trans
    ((DFunLike.congr_fun eq x).trans (dimensionFieldLift_apply C h x))

theorem dimensionFieldLift_one {x : ℂ} (hx : x ∈ K) : dimensionFieldLift C 1 x = x :=
  dimensionFieldLift_apply C 1 ⟨x, hx⟩

theorem dimensionFieldLift_mul (g h : G) {x : ℂ} (hx : x ∈ K) :
    dimensionFieldLift C g (dimensionFieldLift C h x) = dimensionFieldLift C (g*h) x := by
  have e (u : G) : dimensionFieldLift C u x = (u ⟨x,hx⟩ : ℂ) :=
    dimensionFieldLift_apply C u ⟨x,hx⟩
  rw [e h, dimensionFieldLift_apply, e (g*h)]
  rfl

end CatLib.IntrinsicSphericalization
