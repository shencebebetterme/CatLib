/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:40:08 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionRing.Sphericalization.FactorEnumeration
public import CatLib.FusionRing.Sphericalization.SquareMatrixData
public import CatLib.FusionCategory.Sphericalization.IntrinsicFactorSearch

/-! # The closed arbitrary-rank signed obstruction

The only computational input is the ordinary fusion table. For every
bounded signed tensor, the search tests associativity, computes the signed
square-matrix characteristic polynomial, enumerates its monic factors
and applies all Ostrik coefficient congruences before testing the possible
basis signs. An empty result proves sphericality for every complex fusion
category with that numbered table.
-/

@[expose] public section
namespace CatLib.SignedTensorSearch

/-- Positive-degree monic factors of the signed square-matrix characteristic
polynomial, computed from its entries. -/
def intrinsicFactors {r : ℕ} (T : Tensor r) : List MonicData := (squareMatrixData T).factors

theorem intrinsicFactors_complete {r : ℕ} (T : Tensor r) :
    FactorCertificate (IntrinsicSphericalization.signedSquareMatrix T).charpoly (intrinsicFactors T) := by
  rw [← squareMatrixData_polynomial]
  exact (squareMatrixData T).factors_complete

/-- Closed search on an ordinary numbered fusion table alone. The inexpensive
sign test runs before characteristic polynomials and factors are computed. -/
def computedObstructions {r : ℕ} (N : FusionTable r) : Finset (Tensor r) :=
  (obstructions N (fun _ => true)).filter (fun T => spectralTest intrinsicFactors (fun _ _ => true) T=true)

theorem computedObstructions_eq {r : ℕ} (N : FusionTable r) :
    computedObstructions N = obstructions N (spectralTest intrinsicFactors (fun _ _ => true)) := by
  ext T
  simp only [computedObstructions,obstructions,Finset.mem_filter,mem_candidates,and_true]
  tauto

/-- On the one-element fusion basis both allowable signed tensors pass
the spectral test and are gauge-saturated. -/
theorem rank_one_search : computedObstructions (fun _ _ _ : Fin 1 => 1)=∅ := by
  apply Finset.card_eq_zero.mp
  decide +kernel

/-- The degree-one signed square matrix has the single nonconstant monic
factor X−1 in the normal executable enumeration. -/
theorem rank_one_factors : intrinsicFactors (fun _ _ _ : Fin 1 => (1:ℤ))=[⟨[-1]⟩] := by decide +kernel

end CatLib.SignedTensorSearch

namespace CatLib.IntrinsicSphericalization
open CategoryTheory SignedTensorSearch
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : ℕ} (e : Fin r ≃ SimpleClass C)

/-- A positive result of the complete finite algorithm implies a spherical
structure, without a certificate, an auxiliary spectral hypothesis or a
duality condition on the simples. -/
theorem spherical_of_computedObstructions_empty
    (empty : computedObstructions (categoryTable ℂ e)=∅) : AdmitsSphericalStructure C :=
  spherical_of_factor_search e intrinsicFactors (fun T _ => intrinsicFactors_complete T) (computedObstructions_eq _ ▸ empty)

/-- The actual tensor of a nonspherical complex fusion category survives
the fully computed search. -/
theorem actual_mem_computedObstructions (nonsph : ¬AdmitsSphericalStructure C) :
    signedTensor e ∈ computedObstructions (categoryTable ℂ e) := by
  rw [computedObstructions_eq]
  exact (nonspherical_mem_factor_search e (FusionCenter.simpleDoubleDualIso ℂ) intrinsicFactors
    (fun T _ => intrinsicFactors_complete T) nonsph).1

end CatLib.IntrinsicSphericalization
