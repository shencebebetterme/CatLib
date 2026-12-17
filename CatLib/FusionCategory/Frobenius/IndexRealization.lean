/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 10:02:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusIndex
public import CatLib.FusionCategory.Frobenius.LocalIndex
public import CatLib.FusionCategory.Frobenius.LocalDivisibility
public import CatLib.FusionCategory.LocalModuleRibbon
public import CatLib.TensorCategory.Module.FrobeniusCoalgebra
import CatLib.Models.SlTwo.SU2

/-! # Realization by matrix algebras (Theorem 12.1)

The construction needs only a simple object of the indicated FP dimension.
The Frobenius form exists without unitarity, a braiding or a pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory Limits MonoidalCategory MonObj RightModules FrobeniusPairing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

theorem regularEnd_dimension (X : C) :
    fusionFPDim ℂ (X ⊗ (Xᘁ : C)) = fusionFPDim ℂ X ^ 2 := by
  let := regularLinearModuleCategory (C := C) ℂ
  let := SimpleClass.fintype ℂ C
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  exact Local.internalEnd_fpDim (Local.regular_vector C) (Local.regular_ind C)
    (IsMultifusionCategory.semisimple (k := ℂ))
    (fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))).symm
    (ModuleInternalHom.regular X X)

/-- Every algebra with simple regular right module is Frobenius. The
transpose of a nonzero form is monic and has equal source and target
dimensions, so its image is the entire dual. -/
theorem frobenius_of_simple_regular (A : C) [MonObj A] [Simple (regular A)] :
    ∃ c : ComonObj A, @IsFrobeniusAlgebraObject C _ _ A _ c := by
  have conn := connected_of_simple_regular ℂ A
  obtain ⟨t, nt⟩ := exists_nonzero_form_of_unit ℂ (A := A) (by rw [conn]; decide)
  let : Mono (toDual t) := mono_of_simple_regular nt
  let : IsIso (toDual t) := by
    have e := regularEnd_dimension A
    rw [fusionFPDim_tensor, pow_two, mul_right_inj' (RestrictionIndex.pos A).ne'] at e
    by_contra h
    linarith [fusionFPDim_gap_of_mono ℂ (toDual t) h]
  let : ExactPairing A A := exactPairingCongrRight (asIso (toDual t))
  have cap : ε_ A A = μ[A] ≫ t := toDual_evaluation t
  exact ⟨FrobeniusPairing.comonObj t cap, FrobeniusPairing.isFrobenius t cap⟩

/-- The denominator algebra is the tensor unit with the canonical Frobenius
structure. The numerator is connected and the inclusion is unital and monic. -/
def RealizedOverUnit (C : Type*) [Category* C] [FusionCategory ℂ C] (q : ℝ) : Prop :=
  ∃ A : Mon C, ∃ c : ComonObj A.X, @IsFrobeniusAlgebraObject C _ _ A.X _ c ∧
    Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 ∧
    ∃ f : 𝟙_ C ⟶ A.X, IsMonHom f ∧ Mono f ∧
      fusionFPDim ℂ A.X / fusionFPDim ℂ (𝟙_ C) = q

/-- Each squared simple dimension occurs as an actual algebra index. -/
theorem realizedOverUnit_of_simple (X : C) [Simple X] :
    RealizedOverUnit C (fusionFPDim ℂ X ^ 2) := by
  let := regularLinearModuleCategory (C := C) ℂ
  let := FusionCategory.simpleUnit (C := C) ℂ
  let A := ModuleInternalHom.endAlgebra (ModuleInternalHom.regular X X)
  have dim : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
    Local.internalEnd_connected (ModuleInternalHom.regular X X)
  have sep : IsSeparableAlgebraObject A.X :=
    ModuleInternalHom.separable_endAlgebra ℂ (fun Y => ModuleInternalHom.regular X Y)
      (IsMultifusionCategory.semisimple (k := ℂ))
  let := simple_regular_of_finrank_one ℂ A.X (semisimple_of_fusion ℂ sep _) dim
  obtain ⟨c, hc⟩ := frobenius_of_simple_regular A.X
  let f : Mon.trivial C ⟶ A := default
  refine ⟨A, c, hc, dim, f.hom, f.isMonHom_hom, mono_of_nonzero_from_simple ?_, ?_⟩
  · intro z
    have h : η[A.X] = 0 := z
    have u := MonObj.one_mul (X := A.X)
    rw [h] at u
    simp only [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at u
    have zero : Limits.IsZero A.X := (Limits.IsZero.iff_id_eq_zero _).mpr (by
      rw [← (λ_ A.X).inv_hom_id, ← u, Limits.comp_zero])
    let : Subsingleton (𝟙_ C ⟶ A.X) := ⟨zero.eq_of_tgt⟩
    exact Nat.zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans dim)
  · rw [fusionFPDim_unit, div_one]
    exact regularEnd_dimension X

/-- The fundamental dimensions used for sharpness in §§10 and 12. -/
def VerlindeFundamentals : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C) (X : C),
    Simple X ∧ fusionFPDim ℂ X = 2 * Real.cos (Real.pi / n)

/-- Use the weight-one line of `SU(2)ₖ` at level `k = n - 2`.
The sine ratio for that line reduces by the double-angle identity. -/
theorem verlindeFundamentals : VerlindeFundamentals := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  let a : SlTwo.Weight k := ⟨1, by omega⟩
  refine ⟨SlTwo.SU2 k, inferInstance, inferInstance, SlTwo.SU2.line k a,
    (SlTwo.SU2.data k).simple_line a, ?_⟩
  have hs : 0 < Real.sin (Real.pi / ((k : ℝ) + 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  rw [SlTwo.SU2.line_fpDim, SlTwo.qdim_eq_div_sin]
  simp only [a, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, one_add_one_eq_two]
  rw [mul_comm Real.pi, mul_div_assoc, Real.sin_two_mul, div_eq_iff hs.ne']
  ring

/-- Sharpness of Theorem 12.1 for every discrete index. -/
theorem theorem12_1_realization (n : ℕ) (hn : 3 ≤ n) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
      RealizedOverUnit C (4 * Real.cos (Real.pi / n) ^ 2) := by
  obtain ⟨C, cat, fus, X, simpX, e⟩ := verlindeFundamentals n hn
  refine ⟨C, cat, fus, ?_⟩
  rw [show 4 * Real.cos (Real.pi / n) ^ 2 = fusionFPDim ℂ X ^ 2 by rw [e]; ring]
  exact realizedOverUnit_of_simple X

end CatLib.Frobenius
