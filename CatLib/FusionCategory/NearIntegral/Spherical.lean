/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:45:23 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Basic
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.FusionRing.NearIntegral.Quadratic

/-! # Near-integral fusion categories are Galois conjugate to pseudo-unitary ones

Dong and Schopieray, arXiv:2407.15955, Lemma 4.1. Work directly in the
intrinsic spherical cover to avoid assuming sphericality of the base.
The signed dimensions on the complement are integers. A conjugation
moving the global FP dimension must move the exceptional signed dimension
as well, since the field of signed dimensions contains the global FP dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory Finset IntermediateField
open FusionCenter IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "L" => SimpleClass C
local notation "s" => BalancedCover.signedCoefficient C
local notation "d" => simpleDimension C
local notation "D" => (fun i : L => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "T" => (univ.erase ρ)
local notation "n" => (fun i : L => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "v" => (fun i : L => s i ρ ρ)
local notation "N" => (∑ i ∈ T, n i ^ 2 : ℤ)
local notation "M" => (∑ i ∈ T, v i ^ 2 : ℤ)

include h

/-- The signed lift of every ordinary label has integer dimension. -/
theorem signed_dimension {i : L} (hi : i ≠ ρ) : d i = (s i ρ ρ : ℂ) := by
  apply mul_right_cancel₀ (show d ρ ≠ 0 from
    simple_quantumDimension_ne_zero ℂ (BalancedCover.lift C ρ.rep).1)
  rw [simpleDimension_product, sum_eq_single ρ]
  · intro l _ hl
    have bound := (BalancedCover.signedCoefficient_bounds C i ρ l).1
    rw [h.no_other_constituent hi hl, Nat.cast_zero] at bound
    rw [abs_nonpos_iff.mp bound, Int.cast_zero, zero_mul]
  · simp

theorem moves_signed_dimension {σ : ℂ ≃ₐ[ℚ] ℂ} (move : σ F ≠ F) : σ (d ρ) ≠ d ρ := by
  intro eq
  let K := dimensionField C
  have fixed : σ.toAlgHom.comp K.val = K.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨i,rfl⟩
    change σ (d i) = d i
    by_cases hi : i = ρ
    · exact hi.symm ▸ eq
    rw [h.signed_dimension hi, map_intCast]
  exact move (DFunLike.congr_fun fixed ⟨F, globalFPDim_mem_dimensionField⟩)

theorem mass : ∑ i ∈ T, D i ^ 2 = (N : ℝ) := by
  rw [Int.cast_sum]
  exact sum_congr rfl fun i hi => by
    simp only [h.fusion_natural (mem_erase.mp hi).1, Int.cast_pow, Int.cast_natCast]

theorem global_eq : F = (N : ℂ) + (D ρ : ℂ) ^ 2 := by
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
  change ((∑ i : L, D i ^ 2 : ℝ) : ℂ) = _
  rw [← sum_erase_add _ _ (mem_univ ρ), h.mass, Complex.ofReal_add, Complex.ofReal_intCast,
    Complex.ofReal_pow]

theorem mass_positive : 0 < N := by
  obtain ⟨S,mem⟩ := h
  have i := (mem _).mp S.unit
  have pos := fusionFPDim_rep_pos ℂ (fusionUnitClass (C := C) ℂ)
  rw [IsNearIntegralAt.fusion_natural ⟨S,mem⟩ i] at pos
  have p : 0 < n (fusionUnitClass ℂ) := by
    dsimp only
    exact_mod_cast pos
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨_, mem_erase.mpr ⟨i,mem_univ _⟩, pow_pos p 2⟩

theorem signed_global (e : ∀ i : L, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso ℂ e = (M : ℂ) + d ρ ^ 2 := by
  rw [intrinsicDimension_eq_sum C e, ← sum_erase_add _ _ (mem_univ ρ), Int.cast_sum]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h.signed_dimension (mem_erase.mp hi).1, Int.cast_pow]

theorem signed_quadratic : d ρ ^ 2 = (s ρ ρ ρ : ℂ) * d ρ +
    ((∑ i ∈ T, s ρ ρ i * v i : ℤ) : ℂ) := by
  rw [sq, simpleDimension_product, ← sum_erase_add _ _ (mem_univ ρ), add_comm, Int.cast_sum]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h.signed_dimension (mem_erase.mp hi).1, Int.cast_mul]

theorem signed_constant_bound : |∑ i ∈ T, s ρ ρ i * v i| ≤ N := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have eq := (h.square_multiplicity (mem_erase.mp hi).1).trans
    (h.fusion_natural (mem_erase.mp hi).1)
  have mult : fusionMultiplicity ℂ ρ.rep ρ.rep i.rep = fusionMultiplicity ℂ i.rep ρ.rep ρ.rep :=
    by exact_mod_cast eq
  have left := (BalancedCover.signedCoefficient_bounds C ρ ρ i).1
  rw [mult] at left
  rw [abs_mul, sq]
  exact mul_le_mul left (BalancedCover.signedCoefficient_bounds C i ρ ρ).1
    (abs_nonneg _) (Int.natCast_nonneg _)

omit h in
private theorem signed_mass_le (ρ : L) :
    (∑ i ∈ univ.erase ρ, BalancedCover.signedCoefficient C i ρ ρ ^ 2) ≤
      ∑ i ∈ univ.erase ρ, (fusionMultiplicity ℂ i.rep ρ.rep ρ.rep : ℤ) ^ 2 := by
  apply sum_le_sum
  intro i _
  simpa using pow_le_pow_left₀ (abs_nonneg _) (BalancedCover.signedCoefficient_bounds C i ρ ρ).1 2

theorem conjugate_dimension :
    ∃ e : ∀ i : L, i.rep ≅ (doubleDual C).obj i.rep, ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      σ (categoricalDimOfIso ℂ e) = F := by
  by_cases weak : IsWeaklyIntegralFusion (C := C) ℂ
  · obtain ⟨e,he⟩ := pseudoUnitary_of_weaklyIntegral weak
    exact ⟨e, 1, he⟩
  have moved : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ F ≠ F := by
    by_contra! fixed
    have int : IsIntegral ℤ F :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr (fusionGlobalFPDim_isIntegral ℂ)
    obtain ⟨m,hm⟩ := integer_of_fixed_complex int fixed
    exact weak ⟨m, by exact_mod_cast hm.symm⟩
  obtain ⟨σ,move⟩ := moved
  have mu : σ (D ρ : ℂ) ≠ (D ρ : ℂ) := by
    intro eq
    apply move
    rw [h.global_eq, map_add, map_intCast, map_pow, eq]
  let e := simpleDoubleDualIso (C := C) ℂ
  have nz : categoricalDimOfIso ℂ e ≠ 0 := by
    have pos := (conjugate_intrinsicDimension_bounds e 1).2.1
    intro eq
    simp [eq] at pos
  have q := BalancedCover.dimension_quotient C e
  rw [h.signed_global e] at nz q
  rw [h.global_eq] at q
  have hu : (D ρ : ℂ) ^ 2 = ((n ρ : ℤ) : ℂ) * (D ρ : ℂ) + (N : ℂ) := by
    have eq := h.quadratic
    rw [h.mass] at eq
    simpa only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_intCast, Int.cast_natCast] using
      congrArg Complex.ofReal eq
  have result := NearIntegral.conjugate_of_quadratic σ h.mass_positive
    (sum_nonneg fun _ _ => sq_nonneg _) (signed_mass_le ρ) h.signed_constant_bound
    (BalancedCover.signedCoefficient_bounds C ρ ρ ρ).1 h.signed_quadratic hu
    (h.moves_signed_dimension move) mu nz q
  refine ⟨e, ?_⟩
  rw [h.signed_global e, h.global_eq]
  exact result.elim (fun e => ⟨1, e⟩) (fun e => ⟨σ, e⟩)

/-- Lemma 4.1. No choice of pivotal structure is required as input. -/
theorem spherical_and_pseudoUnitary_conjugate :
    AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C := by
  obtain ⟨e,σ,he⟩ := h.conjugate_dimension
  exact ⟨spherical_of_conjugate_dimension e σ he, σ, pseudoUnitary_conjugate_of_dimension σ e he⟩

end CatLib.IsNearIntegralAt
