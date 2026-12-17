/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:31:17 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicReciprocalTraces
public import CatLib.Classification.RankThree.Cubic.CyclotomicComplex

/-! # Comparing two cubic spectra at their largest signed conjugate -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField
open scoped Classical

/-- The first family of lifts is the identity on the cubic field at zero.
Translating the second family by a fixed conjugation puts the largest
real part of a prescribed field element at zero. -/
theorem cubic_aligned_lifts (K : IntermediateField ℚ ℂ) [IsGalois ℚ K]
    (deg : Module.finrank ℚ K=3) (E : K) :
    ∃ (σ ξ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)) (γ : ℂ ≃ₐ[ℚ] ℂ),
      (∀ i (x : K),τ i x=σ i x) ∧ (∀ x : K,τ 0 x=x) ∧
      (∀ i (x : K),τ i (γ x)=ξ i x) ∧
      (∀ i,(τ i (γ E)).re≤(γ E).re) ∧ (τ 0 (γ E)=γ E) ∧
      ∃ π : Equiv.Perm (Fin 3),∀ i (x : K),τ i (γ x)=τ (π i) x := by
  obtain ⟨φ,v,lifts,_⟩ := RankThree.three_complex_lifts K deg
  let h := Equiv.swap (0:Fin 3) (φ.symm K.val)
  let σ := h.trans φ
  let τ (i) := v (h i)
  have lift (i) (x : K) : τ i x=σ i x := lifts (h i) x
  have zero (x : K) : τ 0 x=x := by
    rw [lift]
    simp [σ,h]
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => (τ j E).re) Finset.univ_nonempty
  let γ := τ j
  let f := γ.restrictNormal K
  let shift : (K →ₐ[ℚ] ℂ) ≃ (K →ₐ[ℚ] ℂ) := {
    toFun := fun ψ => ψ.comp f.toAlgHom
    invFun := fun ψ => ψ.comp f.symm.toAlgHom
    left_inv := fun ψ => by ext x; simp
    right_inv := fun ψ => by ext x; simp }
  let ξ := σ.trans shift
  let π := ξ.trans σ.symm
  have val (x : K) : (f x:ℂ)=γ x := AlgEquiv.restrictNormal_commutes γ K x
  have vfix (i) (x : K) : τ i (γ x)=ξ i x := by
    rw [←val x]
    exact lift i (f x)
  have perm (i) (x : K) : τ i (γ x)=τ (π i) x := by
    rw [vfix,lift];simp [π]
  refine ⟨σ,ξ,τ,γ,lift,zero,vfix,fun i => ?_,?_,π,perm⟩
  · rw [perm];exact maximal _ (Finset.mem_univ _)
  · rw [←val E,zero]

/-- The trace of an algebraic integer in the cubic field, evaluated using
any full set of its complex embeddings, is an ordinary integer. -/
theorem cubic_trace_is_integer (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K),τ i x=σ i x)
    (x : K) (int : IsIntegral ℤ (x:ℂ)) : ∃ z : ℤ,(z:ℂ)=∑ i,τ i x := by
  have ix : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B:=ℂ)).mp int
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L:=ℚ) ix)
  refine ⟨z,?_⟩
  simp only [lift]
  rw [σ.sum_comp (fun f => f x),←trace_eq_sum_embeddings,←hz]
  norm_cast

end CatLib.RankFour
