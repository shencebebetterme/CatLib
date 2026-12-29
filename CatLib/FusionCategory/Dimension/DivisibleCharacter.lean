/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:40:39 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.CharacterBound
public import CatLib.FusionCategory.Dimension.Lagrange
public import CatLib.NumberTheory.FixedIntegers
public import CatLib.FusionRing.Grading.PrimePower

/-!
# Divisibility and the Perron character

If there are p invertible simples and every other dimension divided by p
is an algebraic integer, all dimensions are integers. Indeed a distinct
Galois conjugate of the Perron row would give 0 = p + p²a by orthogonality.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Algebraic divisibility by the number of invertibles, when this number
exceeds one, forces ordinary integrality of all dimensions. -/
theorem integral_of_divisible_dimensions (s : Finset (SimpleClass C))
    (large : 1 < s.card) (one : ∀ i ∈ s, fusionFPDim ℂ i.rep = 1)
    (div : ∀ i ∉ s, IsIntegral ℤ (fusionFPDim ℂ i.rep / (s.card : ℝ))) :
    IsIntegralFusion (C := C) ℂ := by
  let d (i : SimpleClass C) : ℂ := fusionFPDim ℂ i.rep
  let p : ℂ := s.card
  let χ := Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
  have pn : p ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ.toRingEquiv.toRingHom.comp χ = χ := by
    by_contra ne
    have zero : ∑ i, σ (d i) * d i = 0 := by
      have h := Codegree.cross_character (σ.toRingEquiv.toRingHom.comp χ) χ
      rw [ite_eq_right ne] at h
      simpa [d,χ] using h
    have inner : ∑ i ∈ s, σ (d i) * d i = p := by
      rw [Finset.sum_congr rfl (show ∀ i ∈ s, σ (d i) * d i = 1 from
        fun i hi => by simp [d,one i hi])]
      simp [p]
    let a := ∑ i ∈ sᶜ, σ (d i / p) * (d i / p)
    have ia : IsIntegral ℤ a := by
      apply IsIntegral.sum
      intro i hi
      have h : IsIntegral ℤ (d i / p) := by
        rw [show d i / p = ((fusionFPDim ℂ i.rep / (s.card : ℝ) : ℝ) : ℂ) by simp [d,p]]
        exact (div i (Finset.mem_compl.mp hi)).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)
      exact (h.map (σ.toAlgHom.restrictScalars ℤ)).mul h
    have outer : ∑ i ∈ sᶜ, σ (d i) * d i = p ^ 2 * a := by
      unfold a
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_div₀,show σ p = p by simp [p]]
      field_simp
    rw [← Finset.sum_add_sum_compl s,inner,outer] at zero
    have val : (1 : ℂ) / (s.card : ℂ) = -a := by
      apply (div_eq_iff pn).mpr
      apply mul_left_cancel₀ pn
      change p * 1 = p * (-a * p)
      linear_combination zero
    have bad : s.card ∣ 1 := by
      apply dvd_of_integral_natCast_div (K := ℂ) (by omega)
      rw [Nat.cast_one,val]
      exact ia.neg
    exact large.ne' (Nat.dvd_one.mp bad)
  intro X
  have int : IsIntegral ℤ (fusionFPDim ℂ X : ℂ) :=
    (fusionFPDim_isIntegral ℂ X).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  obtain ⟨n,hn⟩ := integer_of_fixed_complex int (fun σ => by
    simpa [χ] using DFunLike.congr_fun (fixed σ) (GrothendieckRing.of X))
  exact ⟨n,by exact_mod_cast hn.symm⟩

end CatLib
