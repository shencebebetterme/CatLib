/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:33:59 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.FiniteSearch
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber
public import CatLib.FusionCategory.Sphericalization.IntrinsicPolynomial
public import CatLib.FusionRing.Sphericalization.FactorSearch

/-! # Intrinsic d-number filters in arbitrary rank

The minimal polynomial of the intrinsic dimension divides the characteristic
polynomial of the square-matrix sum. Its entire Ostrik coefficient test
therefore survives a complete finite list of monic divisors.
-/

@[expose] public section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory Polynomial SignedTensorSearch

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : ℕ} (e : Fin r ≃ SimpleClass C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)

/-- The actual intrinsic minimal polynomial occurs as an eligible
positive-degree factor for every certified complete list of factors. -/
theorem intrinsicMinpoly_mem_eligibleFactors (L : List MonicData)
    (cert : FactorCertificate (signedSquareMatrix (signedTensor e)).charpoly L) :
    ∃ row ∈ eligibleFactors L, row.polynomial=minpoly ℤ (categoricalDimOfIso ℂ s) := by
  have int := intrinsicDimension_isIntegral s
  exact (eligibleFactors_iff cert _).mpr ⟨minpoly.monic int,minpoly.natDegree_pos int,
    intrinsicMinpoly_dvd_squareMatrix e s,intrinsicDimension_ostrik s⟩

/-- Additional finite degree, norm or trace tests need only be proved on
the actual minimal-polynomial row. Ostrik's entire coefficient test is
automatic. -/
theorem intrinsic_spectralTest (L : Tensor r → List MonicData) (accept : Tensor r → MonicData → Bool)
    (cert : FactorCertificate (signedSquareMatrix (signedTensor e)).charpoly (L (signedTensor e)))
    (pass : ∀ row ∈ L (signedTensor e), row.polynomial=minpoly ℤ (categoricalDimOfIso ℂ s) →
      accept (signedTensor e) row=true) : spectralTest L accept (signedTensor e)=true := by
  obtain ⟨row,mem,h⟩ := intrinsicMinpoly_mem_eligibleFactors e s _ cert
  exact List.any_eq_true.mpr ⟨row,mem,pass row (List.mem_filter.mp mem).1 h⟩

/-- A successful finite computation proves sphericality in any rank,
using only the certified factor lists of the signed square matrices. -/
theorem spherical_of_factor_search (L : Tensor r → List MonicData)
    (cert : ∀ T ∈ tensors (categoryTable ℂ e), FactorCertificate (signedSquareMatrix T).charpoly (L T))
    (empty : obstructions (categoryTable ℂ e) (spectralTest L (fun _ _ => true))=∅) :
    AdmitsSphericalStructure C := by
  apply spherical_of_obstructions_empty e _ _ empty
  exact intrinsic_spectralTest e (FusionCenter.simpleDoubleDualIso ℂ) _ _
    (cert _ (mem_tensors.mpr (signedTensor_bounds e))) (by simp)

/-- Conversely a nonspherical category supplies its actual signed
tensor and an actual minimal-polynomial witness to the surviving list. -/
theorem nonspherical_mem_factor_search (L : Tensor r → List MonicData)
    (cert : ∀ T ∈ tensors (categoryTable ℂ e), FactorCertificate (signedSquareMatrix T).charpoly (L T))
    (nonsph : ¬AdmitsSphericalStructure C) :
    signedTensor e ∈ obstructions (categoryTable ℂ e) (spectralTest L (fun _ _ => true)) ∧
      ∃ row ∈ eligibleFactors (L (signedTensor e)), row.polynomial=minpoly ℤ (categoricalDimOfIso ℂ s) := by
  have c := cert _ (mem_tensors.mpr (signedTensor_bounds e))
  exact ⟨actual_mem_obstructions e _ (intrinsic_spectralTest e s _ _ c (by simp)) nonsph,
    intrinsicMinpoly_mem_eligibleFactors e s _ c⟩

end CatLib.IntrinsicSphericalization
