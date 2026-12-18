/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:51:31 +08:00
-/
module

public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Comparing the square of a conjugate with the original integer

For an element t of a number field of degree r with norm N, the
product of the conjugates of t^(r+1)/N is N. Removing one factor
therefore gives N²/t^(r+1). This permits a one-power relaxation of
the d-number criterion when only divisibility into squares is needed.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open Finset IntermediateField Module
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def normRatio (t : ℂ) :=
  t ^ (finrank ℚ ℚ⟮t⟯ + 1) / (Algebra.norm ℚ (AdjoinSimple.gen ℚ t) : ℂ)

theorem norm_square {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    (t : K) (nz : (t : ℂ) ≠ 0) (m : ℤ)
    (test : IsIntegral ℤ ((m : ℂ) * ((t : ℂ) ^ (finrank ℚ K + 1) / (Algebra.norm ℚ t : ℂ))))
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    IsIntegral ℤ ((m : ℂ) * (σ (t : ℂ) ^ 2 / (t : ℂ))) := by
  let J := K →ₐ[ℚ] ℂ
  let N := (Algebra.norm ℚ t : ℂ)
  let r := finrank ℚ K
  have pos : 0 < r := finrank_pos
  have card : Fintype.card J = r := by
    rw [Fintype.card_eq_nat_card,← Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable]
  have product : ∏ j : J, j t = N := by rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ]; rfl
  have ne : N ≠ 0 := by
    rw [← product]
    exact prod_ne_zero_iff.mpr (fun j _ => (map_ne_zero j).mpr
      (fun h => nz (by rw [h]; rfl)))
  have conjugate (τ : ℂ ≃ₐ[ℚ] ℂ) :
      IsIntegral ℤ ((m : ℂ) * (τ (t : ℂ) ^ (r+1) / N)) := by
    have h : IsIntegral ℤ (τ ((m : ℂ) * ((t : ℂ) ^ (r+1) / N))) :=
      test.map τ.toRingEquiv.toRingHom.toIntAlgHom
    rwa [map_mul,map_intCast,map_div₀,map_pow,show τ N = N from map_ratCast _ _] at h
  let S := (univ : Finset J).erase K.val
  have rest : (∏ j ∈ S, j t) = N / (t : ℂ) := by
    apply (eq_div_iff nz).mpr
    rw [← product]
    exact prod_erase_mul _ _ (mem_univ K.val)
  have size : S.card = r - 1 := by rw [show S = univ.erase K.val from rfl,
    card_erase_of_mem (mem_univ _),card_univ,card]
  have comp : IsIntegral ℤ ((m : ℂ)^(r-1) * (N ^ 2 / (t : ℂ)^(r+1))) := by
    have h : IsIntegral ℤ (∏ j ∈ S, (m : ℂ) * (j t ^ (r+1) / N)) := by
      apply IsIntegral.prod
      intro j _
      obtain ⟨τ,eq⟩ := extend_complex_embedding K j
      rw [← eq]
      exact conjugate τ
    rw [prod_mul_distrib,prod_const,prod_div_distrib,prod_const,prod_pow,rest,div_pow,size] at h
    have pe : N^(r+1) = N^2 * N^(r-1) := by rw [← pow_add,show 2+(r-1)=r+1 by omega]
    rw [pe] at h
    convert h using 1
    field_simp
  apply IsIntegral.of_pow (by omega : 0 < r+1)
  convert ((conjugate σ).pow 2).mul comp using 1
  rw [mul_pow,div_pow,← pow_mul, mul_comm 2 (r+1),pow_mul,
    show (m : ℂ) ^ (r+1) = (m : ℂ)^2 * (m : ℂ)^(r-1) by
      rw [← pow_add,show 2+(r-1)=r+1 by omega]]
  field_simp


theorem normRatio_compare {t : ℂ} (alg : IsIntegral ℤ t) (nz : t ≠ 0)
    {m : ℤ} (h : IsIntegral ℤ ((m : ℂ) * normRatio t)) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    IsIntegral ℤ ((m : ℂ) * (σ t ^ 2 / t)) := by
  let : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional (alg.tower_top (A := ℚ))
  exact norm_square (AdjoinSimple.gen ℚ t) nz m h σ

theorem normRatio_half {y : ℂ} (alg : IsIntegral ℤ y) (nz : y ≠ 0)
    {m : ℤ} (h : IsIntegral ℤ ((m : ℂ) * normRatio (y ^ 2))) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    IsIntegral ℤ ((m : ℂ) * σ (y ^ 2) / y) := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [div_pow,mul_pow,sq (m : ℂ),mul_assoc,mul_div_assoc,mul_div_assoc]
  exact (isIntegral_intCast m).mul (normRatio_compare (alg.pow _) (pow_ne_zero _ nz) h σ)

end CatLib.Frobenius.Tower.OrbitDegree
