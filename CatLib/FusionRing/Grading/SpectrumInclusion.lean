/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:14:09 +08:00
-/
module

public import CatLib.FusionRing.Grading.PeripheralSpectrum
public import CatLib.FusionRing.Dimension.FPDimIntegrality

/-! # Spectra of left multiplication under ring embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.PositiveBasis
open Polynomial
open scoped Classical
variable {I A : Type*} [Fintype I] [Ring A] (B : PositiveBasis I A)
set_option backward.isDefEq.respectTransparency false
/-- Right translation gives an eigenfunctional nonzero at the unit. -/
theorem normalized_eigenfunctional {x : A} {z : ℂ} (h : z ∈ B.leftSpectrum x) :
    ∃ v : A →ₗ[ℤ] ℂ, v 1 ≠ 0 ∧ ∀ a, v (x*a) = z * v a := by
  obtain ⟨v,nv,e⟩ := (B.mem_leftSpectrum_iff x z).mp h
  obtain ⟨a,ne⟩ : ∃ a, v a ≠ 0 := by by_contra! all; exact nv (LinearMap.ext all)
  refine ⟨v.comp (LinearMap.mulRight ℤ a),by simpa,fun y => ?_⟩
  change v (x*y*a) = z * v (y*a)
  rw [mul_assoc,e]

theorem root_of_leftSpectrum {x : A} {z : ℂ} (h : z ∈ B.leftSpectrum x)
    {p : ℤ[X]} (zero : aeval x p = 0) : aeval z p = 0 := by
  obtain ⟨v,nv,e⟩ := B.normalized_eigenfunctional h
  have power (n : ℕ) : v (x^n) = z^n * v 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',e,ih,pow_succ',mul_assoc]
  have eq (q : ℤ[X]) : v (aeval x q) = aeval z q * v 1 := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,add_mul]
    | monomial n a =>
      simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
        map_smul,power]
  exact (mul_eq_zero.mp (by rw [← eq,zero,map_zero] : aeval z p * v 1 = 0)).resolve_right nv

variable {J D : Type*} [Fintype J] [Ring D] (P : PositiveBasis J D) (f : A →+* D)

/-- No assumption on the map of distinguished bases is needed. -/
theorem leftSpectrum_map_subset (x : A) : P.leftSpectrum (f x) ⊆ B.leftSpectrum x := by
  intro z hz
  obtain ⟨v,nv,e⟩ := P.normalized_eigenfunctional hz
  refine (B.mem_leftSpectrum_iff _ _).mpr ⟨v.comp f.toIntLinearMap,fun zero => nv ?_,fun y => ?_⟩
  · have l := LinearMap.congr_fun zero 1
    change v (f 1) = 0 at l
    rwa [map_one] at l
  change v (f (x*y)) = z * v (f y)
  rw [map_mul,e]

theorem leftSpectrum_embedding (hf : Function.Injective f) (x : A) :
    P.leftSpectrum (f x) = B.leftSpectrum x := by
  refine Set.Subset.antisymm (B.leftSpectrum_map_subset P f x) ?_
  intro z hz
  apply (spectrum_integer_matrix _ z).mpr
  apply B.root_of_leftSpectrum hz
  apply hf
  rw [map_zero]
  change f.toIntAlgHom _ = 0
  rw [← aeval_algHom_apply]
  exact Algebra.aeval_charpoly_leftMulMatrix P.basis (f x)

theorem index_embedding (hf : Function.Injective f) (x : A) (dim : P.fpDim (f x) = B.fpDim x) :
    P.imprimitivityIndex (f x) = B.imprimitivityIndex x := by
  rw [imprimitivityIndex,imprimitivityIndex,B.leftSpectrum_embedding P f hf,dim]
end CatLib.PositiveBasis
