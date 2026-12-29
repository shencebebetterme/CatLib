/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:09:43 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spherical
public import CatLib.FusionCategory.Dimension.SphericalGlobalDNumber

/-! # The exceptional multiplicity in the irrational case

An automorphism moving the global Perron dimension exchanges the two
roots of the pivotal dimension quadratic. Central induction realizes the
quotient of the two global dimensions as the dimension of an object.
Its multiplicity at the exceptional simple is exactly κ/N.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "L" => SimpleClass C
local notation "d" => (fun i : L => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : L => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep
local notation "D" => fusionFPDim ℂ ρ.rep
local notation "F" => fusionGlobalFPDim (C := C) ℂ
include h


/-- Every pivotal dimension agrees with FP dimension away from ρ. -/
theorem pivotal_dimension {i : L} (hi : i ≠ ρ) :
    pivotalDimension ℂ p i.rep = d i := by
  apply mul_right_cancel₀ (show pivotalDimension ℂ p ρ.rep ≠ 0 from
    simple_quantumDimension_ne_zero ℂ (X := ρ.rep) (p.iso.app ρ.rep))
  rw [← pivotalDimension_tensor, pivotalDimension_sum_simples, sum_eq_single ρ]
  · simp only [h.fusion_natural hi, Complex.ofReal_natCast, fusionMultiplicity]
  · intro l _ hl
    have e : Module.finrank ℂ (l.rep ⟶ i.rep ⊗ ρ.rep) = 0 := h.no_other_constituent hi hl
    rw [e, Nat.cast_zero, zero_mul]
  · simp

theorem square_sum (f : L → ℂ) (hf : ∀ i, i ≠ ρ → f i = d i) :
    ∑ i : L, (fusionMultiplicity ℂ ρ.rep ρ.rep i.rep : ℂ) * f i =
      N + (κ : ℂ) * f ρ := by
  rw [← sum_erase_add _ _ (mem_univ ρ), Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  have e := (h.square_multiplicity ne).trans (h.fusion_natural ne)
  have eq : fusionMultiplicity ℂ ρ.rep ρ.rep i.rep =
      fusionMultiplicity ℂ i.rep ρ.rep ρ.rep := by exact_mod_cast e
  simp [eq, hf i ne, h.fusion_natural ne, sq]

theorem fp_square : D ^ 2 = (N : ℝ) + (κ : ℝ) * D := by
  rw [h.quadratic, h.mass, add_comm]

theorem global_real : F = (N : ℝ) + D ^ 2 := by
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
  change (∑ i : L, fusionFPDim ℂ i.rep ^ 2) = _
  rw [← sum_erase_add _ _ (mem_univ ρ), h.mass]

/-- A nonzero exceptional multiplicity makes weak integrality force
integrality of the exceptional dimension. -/
theorem integer_of_weak_ne (weak : IsWeaklyIntegralFusion (C:=C) ℂ) (zero : κ ≠ 0) :
    ∃ z : ℤ, D = z := by
  obtain ⟨m,hm⟩ := weak
  have fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (D : ℂ) = (D : ℂ) := by
    intro σ
    have q : (m : ℂ) = N + ((N : ℂ) + κ * (D : ℂ)) := by
      rw [h.global_real, h.fp_square] at hm
      exact_mod_cast hm.symm
    have move := congrArg σ q
    simp only [map_intCast, map_add, map_mul, map_natCast] at move
    exact mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr zero)
      (add_left_cancel (add_left_cancel (move.symm.trans q)))
  obtain ⟨z,hz⟩ := integer_of_fixed_complex
    ((isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr (fusionFPDim_isIntegral ℂ _)) fixed
  change (z : ℂ) = (D : ℂ) at hz
  exact ⟨z, by exact_mod_cast hz.symm⟩

/-- It suffices to check the exceptional dimension in the case where
its tensor square contains no copy of it. -/
theorem integral_of_weak (weak : IsWeaklyIntegralFusion (C:=C) ℂ)
    (test : κ = 0 → ∃ m : ℤ, D = m) : IsIntegralFusion (C:=C) ℂ := by
  have int : ∃ m : ℤ, D = m := by
    by_cases zero : κ = 0
    · exact test zero
    exact h.integer_of_weak_ne weak zero
  have all (j : L) : ∃ m : ℤ, fusionFPDim ℂ j.rep = m := by
    by_cases e : j = ρ
    · exact e.symm ▸ int
    exact ⟨_, (h.fusion_natural e).trans (Int.cast_natCast _).symm⟩
  choose m hm using all
  intro X
  refine ⟨∑ i : L, (Module.finrank ℂ (i.rep ⟶ X) : ℤ) * m i, ?_⟩
  rw [fusionFPDim_sum_simples]
  simp only [hm, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

theorem pivotal_quadratic : x ^ 2 = N + (κ : ℂ) * x := by
  rw [sq, ← pivotalDimension_tensor, pivotalDimension_sum_simples]
  exact h.square_sum _ (fun _ hi => h.pivotal_dimension _ hi)

theorem pivotal_global : (∑ i : L, pivotalDimension ℂ p i.rep ^ 2) = N + x ^ 2 := by
  rw [← sum_erase_add _ _ (mem_univ ρ), Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  simp [h.pivotal_dimension p ne, h.fusion_natural ne]

theorem fp_root : (d ρ) ^ 2 = N + (κ : ℂ) * d ρ := by
  change (D : ℂ) ^ 2 = (N : ℂ) + (κ : ℂ) * (D : ℂ)
  exact_mod_cast h.fp_square

theorem pivotal_root : x = d ρ ∨ x + d ρ = (κ : ℂ) := by
  have e : (x - d ρ) * (x + d ρ - κ) = 0 := by
    linear_combination h.pivotal_quadratic p - h.fp_root
  simpa only [mul_eq_zero, sub_eq_zero] using e

theorem swap_roots (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ x ≠ x ∧ σ x + x = (κ : ℂ) := by
  have moved : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (F : ℂ) ≠ (F : ℂ) := by
    by_contra! fixed
    have int : IsIntegral ℤ (F : ℂ) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mpr (fusionGlobalFPDim_isIntegral ℂ)
    obtain ⟨m,hm⟩ := integer_of_fixed_complex int fixed
    exact irr ⟨m, by exact_mod_cast hm.symm⟩
  obtain ⟨σ,move⟩ := moved
  have ne : σ (d ρ) ≠ d ρ := by
    intro e
    apply move
    dsimp only at e
    rw [h.global_eq, map_add, map_intCast, map_pow, e]
  have diff : σ x ≠ x := by
    intro eq
    apply ne
    rcases h.pivotal_root p with a | a
    · rw [← a, eq]
    · have b := congrArg σ a
      rw [map_add, map_natCast, eq] at b
      exact add_left_cancel (b.trans a.symm)
  refine ⟨σ, diff, sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr diff))⟩
  have q := congrArg σ (h.pivotal_quadratic p)
  rw [map_pow, map_add, map_intCast, map_mul, map_natCast] at q
  linear_combination q - h.pivotal_quadratic p

theorem projector_dimension (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (swap : σ x + x = (κ : ℂ)) :
    ∃ Y : C, (N : ℂ) * pivotalDimension ℂ p Y = N + κ * x := by
  obtain ⟨Y,eq⟩ := sphericalGlobalDimension_galois_quotient_dimension p hs σ
  refine ⟨Y, ?_⟩
  have nz := (_root_.map_ne_zero σ).mpr (sphericalGlobalDimension_ne_zero p hs)
  rw [← eq, h.pivotal_global, map_add, map_intCast, map_pow]
  rw [h.pivotal_global, map_add, map_intCast, map_pow] at nz
  have prod : x * σ x = -(N : ℂ) := by
    linear_combination x * swap - h.pivotal_quadratic p
  rw [← h.pivotal_quadratic, ← mul_div_assoc, div_eq_iff nz]
  linear_combination -(x * σ x - N) * prod

theorem object_dimension (Y : C) :
    ∃ m : ℤ, pivotalDimension ℂ p Y = m + (Module.finrank ℂ (ρ.rep ⟶ Y) : ℂ) * x := by
  refine ⟨∑ i ∈ univ.erase ρ, (Module.finrank ℂ (i.rep ⟶ Y) : ℤ) * n i, ?_⟩
  rw [pivotalDimension_sum_simples, ← sum_erase_add _ _ (mem_univ ρ), Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  simp [h.pivotal_dimension p ne, h.fusion_natural ne]

/-- Dong–Schopieray, Lemma 4.3. -/
theorem mass_dvd_kappa (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) : N ∣ (κ : ℤ) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨Y,eq⟩ := h.projector_dimension p hs σ swap
  obtain ⟨m,hm⟩ := h.object_dimension p Y
  rw [hm] at eq
  have e := congrArg σ eq
  simp only [map_add, map_mul, map_intCast, map_natCast] at e
  refine ⟨Module.finrank ℂ (ρ.rep ⟶ Y), ?_⟩
  have id : (κ : ℂ) = N * (Module.finrank ℂ (ρ.rep ⟶ Y) : ℂ) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination eq - e
  exact_mod_cast id

theorem weak_iff_categorical (e : ∀ i : L, i.rep ≅ (doubleDual C).obj i.rep) :
    IsWeaklyIntegralFusion (C := C) ℂ ↔ ∃ m : ℤ, categoricalDimOfIso ℂ e = m := by
  constructor
  · intro weak
    obtain ⟨f,eq⟩ := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral weak
    obtain ⟨m,hm⟩ := weak
    refine ⟨m, ?_⟩
    rw [categoricalDimOfIso_independent ℂ e f, eq, hm, Complex.ofReal_intCast]
  · rintro ⟨m,hm⟩
    obtain ⟨f,σ,eq⟩ := h.conjugate_dimension
    rw [categoricalDimOfIso_independent ℂ f e, hm, map_intCast] at eq
    exact ⟨m,by exact_mod_cast eq.symm⟩

end CatLib.IsNearIntegralAt
