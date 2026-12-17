/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:28:19 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.IntrinsicField
public import CatLib.FusionRing.Dimension.FPDimIntegrality
public import CatLib.FusionRing.Sphericalization.SquareMatrixData

/-! # A rank-degree polynomial for the intrinsic global dimension

For signed multiplication matrices `M i`, the signed dimension character
is a common eigenvector. The sum of the squares of the matrices therefore
has the intrinsic global dimension as an eigenvalue.
-/
@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory FusionCenter Matrix Polynomial
open scoped Classical

/-- Every nonzero complex character of an integral tensor gives an
explicit root of the square-matrix polynomial. -/
theorem character_aeval_squareMatrix {r : ℕ} (T : Fin r → Fin r → Fin r → ℤ)
    (d : Fin r → ℂ) (nz : d≠0)
    (mult : ∀ k i,d k*d i=∑ j,(T k i j:ℂ)*d j) :
    aeval (∑ i,d i^2) (signedSquareMatrix T).charpoly=0 := by
  let M (k : Fin r) := Matrix.of (fun i j => (T k i j : ℂ))
  have eig (k) : M k *ᵥ d = d k • d := funext fun i => (mult k i).symm
  have matrix : (signedSquareMatrix T).map (Int.castRingHom ℂ)=∑ k,M k*M k := by
    rw [←RingHom.mapMatrix_apply]
    simp only [signedSquareMatrix,map_sum,map_mul]
    rfl
  have sp := PositiveBasis.spectrum_integer_matrix (signedSquareMatrix T) (∑ i,d i^2)
  have dec : (fun a b : Fin r => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Fin r)) := Subsingleton.elim _ _
  rw [dec] at sp
  apply sp.mp
  apply (mem_spectrum_iff_mulVec_eigen ((signedSquareMatrix T).map (Int.castRingHom ℂ)) (∑ i,d i^2)).mpr
  refine ⟨d,nz,?_⟩
  rw [matrix,sum_mulVec]
  simp only [←mulVec_mulVec,eig,mulVec_smul,smul_smul]
  simp only [←pow_two,←Finset.sum_smul]

variable {r : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The actual intrinsic dimension is a root of the characteristic polynomial
of the signed integer matrix for every numbering of the simples. -/
theorem intrinsicDimension_aeval_squareMatrix (e : Fin r ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C,i.rep ≅ (doubleDual C).obj i.rep) :
    aeval (categoricalDimOfIso ℂ s) (signedSquareMatrix (signedTensor e)).charpoly=0 := by
  rw [intrinsicDimension_eq_sum C s,←e.sum_comp (fun i => simpleDimension C i ^ 2)]
  apply character_aeval_squareMatrix (signedTensor e) (fun i => simpleDimension C (e i))
  · intro eq
    have z := congrFun eq (e.symm (fusionUnitClass ℂ))
    simp only [Equiv.apply_symm_apply,simpleDimension_unit,Pi.zero_apply,one_ne_zero] at z
  · exact simpleDimension_product_numbered C e

/-- The minimal polynomial is an actual divisor of this rank-degree monic
integer polynomial. -/
theorem intrinsicMinpoly_dvd_squareMatrix (e : Fin r ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C,i.rep ≅ (doubleDual C).obj i.rep) :
    minpoly ℤ (categoricalDimOfIso ℂ s) ∣ (signedSquareMatrix (signedTensor e)).charpoly := by
  have root := intrinsicDimension_aeval_squareMatrix e s
  exact minpoly.isIntegrallyClosed_dvd ⟨_,Matrix.charpoly_monic _,root⟩ root

/-- An integer-polynomial form of the rank bound. -/
theorem intrinsicMinpoly_degree_le (e : Fin r ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C,i.rep ≅ (doubleDual C).obj i.rep) :
    (minpoly ℤ (categoricalDimOfIso ℂ s)).natDegree≤r := by
  simpa using natDegree_le_of_dvd (intrinsicMinpoly_dvd_squareMatrix e s)
    (Matrix.charpoly_monic (signedSquareMatrix (signedTensor e))).ne_zero

end CatLib.IntrinsicSphericalization
