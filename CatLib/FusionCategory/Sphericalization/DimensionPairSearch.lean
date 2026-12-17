/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:51:55 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.ArithmeticObstruction
public import CatLib.FusionCategory.Sphericalization.ComputedObstruction
public import CatLib.FusionCategory.Sphericalization.DimensionComparison
public import CatLib.NumberTheory.DNumberNormQuotient

/-! # A two-dimension filter for the finite sphericality obstruction

The Perron codegree D and the intrinsic dimension E each pass the full
Ostrik test. The integrality of E/D gives a divisibility between the
absolute norms of their minimal polynomials, and their degrees divide a
common field degree at most the rank.
-/

@[expose] public section
namespace CatLib.SignedTensorSearch

/-- Use the ordinary fusion tensor as an integer tensor. -/
def integerTensor {r : ℕ} (N : FusionTable r) : Tensor r := fun i j k => N i j k

def compatibleDimensions (rank : ℕ) (D E : MonicData) : Bool :=
  decide (Nat.lcm D.degree E.degree ≤ rank ∧ (D.coeff 0).natAbs^E.degree ∣ (E.coeff 0).natAbs^D.degree)

/-- For actual minimal polynomials of d-numbers, the norm part of the
finite test detects exactly the integral quotients. -/
theorem compatibleDimensions_iff (r : ℕ) (D E : MonicData) {x y : ℂ}
    (dx : IsDNumber x) (dy : IsDNumber y) (nx : x ≠ 0)
    (dpoly : D.polynomial=minpoly ℤ x) (epoly : E.polynomial=minpoly ℤ y) :
    compatibleDimensions r D E=true ↔ Nat.lcm D.degree E.degree ≤ r ∧ IsIntegral ℤ (y/x) := by
  rw [compatibleDimensions,decide_eq_true_eq,isIntegral_div_iff_dNumber_norm_dvd dy dx nx,
    ←dpoly,←epoly,MonicData.coeff_polynomial,MonicData.coeff_polynomial,
    MonicData.natDegree_polynomial,MonicData.natDegree_polynomial]

/-- Compute each ordinary factor once, then test the dimension pairs on
the associative signed tables that survive the gauge check. -/
def dimensionPairObstructions {r : ℕ} (N : FusionTable r) : Finset (Tensor r) :=
  let ordinary := eligibleFactors (intrinsicFactors (integerTensor N))
  (obstructions N (fun _ => true)).filter fun T =>
    (eligibleFactors (intrinsicFactors T)).any fun E => ordinary.any fun D => compatibleDimensions r D E

end CatLib.SignedTensorSearch

namespace CatLib.IntrinsicSphericalization
open CategoryTheory FusionCenter CharacterProjector Polynomial SignedTensorSearch IntermediateField
open scoped IntermediateField

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The Perron codegree obeys Ostrik's tests without a chosen pivot. -/
theorem globalFPDim_isDNumber : IsDNumber (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let ψ := Complex.ofRealHom.comp χ
  have eq : dualCodegree ψ = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [dualCodegree,ψ,ModularDimension.character_rightDual χ pos,pow_two]
  exact eq ▸ ordinaryCodegree_isDNumber ψ

theorem globalFPDim_minpoly_dvd {r : ℕ} (e : Fin r ≃ SimpleClass C) :
    minpoly ℤ (fusionGlobalFPDim (C := C) ℂ : ℂ) ∣ (signedSquareMatrix (integerTensor (categoryTable ℂ e))).charpoly := by
  let N := categoryTable ℂ e
  obtain ⟨d,hd⟩ := (categoryTable_laws ℂ e).exists_dimensionCharacter
  have nonzero : (fun i => (d i : ℂ)) ≠ 0 := by
    intro zero
    have h := congrFun zero (e.symm (fusionUnitClass ℂ))
    change (d (e.symm (fusionUnitClass ℂ)) : ℂ) = 0 at h
    exact (hd.positive (e.symm (fusionUnitClass ℂ))).ne' (by exact_mod_cast h)
  have root := character_aeval_squareMatrix (integerTensor N) (fun i => (d i:ℂ)) nonzero
    (fun i j => by simpa [integerTensor,N] using congrArg Complex.ofReal (hd.map_mul i j))
  have eq : (fusionGlobalFPDim (C := C) ℂ : ℂ) = ∑ i, (d i:ℂ)^2 := by
    rw [←categoryTable_globalFPDim ℂ e,FusionTable.globalFPDim]
    simp [hd.fpDim_eq]
  rw [← eq] at root
  exact minpoly.isIntegrallyClosed_dvd (globalFPDim_isDNumber (C := C)).choose root

private theorem minpoly_degree {z : ℂ} (int : IsIntegral ℤ z) :
    (minpoly ℤ z).natDegree = Module.finrank ℚ ℚ⟮z⟯ := by
  rw [adjoin.finrank (int.tower_top (A := ℚ)), minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int,
    (minpoly.monic int).natDegree_map]

/-- Every nonspherical category survives both the arithmetic comparison
and the gauge test, with its two actual minimal polynomials as witnesses. -/
theorem actual_mem_dimensionPairObstructions {r : ℕ} (e : Fin r ≃ SimpleClass C)
    (ns : ¬AdmitsSphericalStructure C) : signedTensor e ∈ dimensionPairObstructions (categoryTable ℂ e) := by
  let s := simpleDoubleDualIso (C := C) ℂ
  let D : ℂ := fusionGlobalFPDim (C := C) ℂ
  let E := categoricalDimOfIso ℂ s
  have dnum : IsDNumber D := globalFPDim_isDNumber
  obtain ⟨d,hd,eqD⟩ := (eligibleFactors_iff (intrinsicFactors_complete (integerTensor (categoryTable ℂ e))) (minpoly ℤ D)).mpr
    ⟨minpoly.monic dnum.choose,minpoly.natDegree_pos dnum.choose,globalFPDim_minpoly_dvd e,
      (isDNumber_iff_minpoly_coeff_dvd dnum.choose).mp dnum⟩
  obtain ⟨g,hg,eqE⟩ := intrinsicMinpoly_mem_eligibleFactors e s _ (intrinsicFactors_complete _)
  have nz : D ≠ 0 := by
    change (fusionGlobalFPDim (C := C) ℂ : ℂ) ≠ 0
    exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne'
  have norm := dnum.minpoly_norm_dvd_of_quotient nz
    (intrinsicDimension_isIntegral s) (RankFour.DualPairCover.dimension_quotient C s)
  have ddeg : d.degree = Module.finrank ℚ ℚ⟮D⟯ := by rw [←d.natDegree_polynomial,eqD,minpoly_degree dnum.choose]
  have edeg : g.degree = Module.finrank ℚ ℚ⟮E⟯ := by
    rw [←g.natDegree_polynomial,eqE,minpoly_degree (intrinsicDimension_isIntegral s)]
  let K := dimensionField C
  let : FiniteDimensional ℚ K := dimensionField_finite C
  have bounds := Nat.lcm_dvd (finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr (globalFPDim_mem_dimensionField (C := C))))
    (finrank_dvd_of_le_right (intrinsicField_le s))
  have rank : Fintype.card (SimpleClass C) = r := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  apply Finset.mem_filter.mpr
  refine ⟨actual_mem_obstructions e _ rfl ns,List.any_eq_true.mpr ⟨g,hg,List.any_eq_true.mpr ⟨d,hd,?_⟩⟩⟩
  apply decide_eq_true
  constructor
  · rw [ddeg,edeg,←rank]
    exact (Nat.le_of_dvd (Module.finrank_pos (R := ℚ) (M := K)) bounds).trans (dimensionField_degree_le_rank C)
  · rw [←d.coeff_polynomial,←g.coeff_polynomial,←d.natDegree_polynomial,←g.natDegree_polynomial,eqD,eqE]
    exact norm

/-- The two-dimension search certifies sphericality from the ordinary table alone. -/
theorem spherical_of_dimensionPairObstructions_empty {r : ℕ} (e : Fin r ≃ SimpleClass C)
    (empty : dimensionPairObstructions (categoryTable ℂ e)=∅) : AdmitsSphericalStructure C := by
  by_contra ns
  simpa [empty] using actual_mem_dimensionPairObstructions e ns

end CatLib.IntrinsicSphericalization
