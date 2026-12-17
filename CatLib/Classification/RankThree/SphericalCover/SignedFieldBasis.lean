/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.SphericalCover.SignedFieldTrace
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Multiplication in the signed cubic dimension field

The trace form divided by the signed global dimension makes the three
dimension coordinates orthonormal. They form a rational basis, with
the signed fusion coefficients as their multiplication constants.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open IntermediateField Matrix
open scoped Matrix
namespace CatLib.RankThree
open SelfDualSphericalization CatLib.RankTwo
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

/-- Signed fusion multiplication holds inside the generated dimension field. -/
theorem liftDimensionInField_mul (i j : Fin 3) :
    liftDimensionInField sd e i * liftDimensionInField sd e j =
      ∑ l, (signedCoefficient sd (e i) (e j) (e l) : ℚ) • liftDimensionInField sd e l := by
  let L := adjoin ℚ (Set.range (liftDimension sd e))
  apply L.val.injective
  rw [map_sum, map_mul]
  calc
    _ = ∑ l : SimpleClass C, (signedCoefficient sd (e i) (e j) l : ℂ) *
        quantumDimension ℂ (lift sd l.rep).1.hom := by
      simpa [L, liftDimensionInField, liftDimension, signedCoefficient] using dimension_product sd (e i) (e j)
    _ = _ := by rw [← e.sum_comp]; simp [L, liftDimensionInField, liftDimension, Algebra.smul_def]

include hu in
/-- The normalized trace pairing of two signed simple dimensions is their Kronecker delta. -/
theorem liftDimension_trace_pair (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) (i j : Fin 3) :
    let L := adjoin ℚ (Set.range (liftDimension sd e))
    let v := liftDimensionInField sd e
    Algebra.trace ℚ L (v i * v j / (v ⬝ᵥ v)) = if i = j then 1 else 0 := by
  dsimp only
  rw [liftDimensionInField_mul, Finset.sum_div, map_sum]
  simp_rw [smul_div_assoc, map_smul, liftDimension_trace sd e hu P hc ht]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hu, signedCoefficient_unit]
  simp [apply_ite]

include hu in
/-- The three dimensions give a rational basis of the cubic field. -/
def signedCoordinateBasis (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    Module.Basis (Fin 3) ℚ (adjoin ℚ (Set.range (liftDimension sd e))) := by
  let L := adjoin ℚ (Set.range (liftDimension sd e))
  let v := liftDimensionInField sd e
  let f (i : Fin 3) : L →ₗ[ℚ] ℚ := (Algebra.trace ℚ L).comp
    (Algebra.lmul ℚ L (v i / (v ⬝ᵥ v)))
  have pair (i j : Fin 3) : f i (v j) = if i = j then 1 else 0 := by
    change (Algebra.trace ℚ L) ((v i / (v ⬝ᵥ v)) * v j) = _
    rw [div_mul_eq_mul_div]
    exact liftDimension_trace_pair sd e hu P hc ht i j
  apply basisOfLinearIndependentOfCardEqFinrank (b := v)
  · exact LinearIndependent.of_pairwise_dual_eq_zero_one v f
      (fun i j h ↦ by simp [pair, h]) (fun i ↦ by simp [pair])
  · simpa using (liftDimensionField_eq_fp sd e hu P hc ht).2.symm

@[simp] theorem signedCoordinateBasis_apply (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) (i : Fin 3) :
    signedCoordinateBasis sd e hu P hc ht i = liftDimensionInField sd e i := by
  simp [signedCoordinateBasis]

/-- The multiplication table in the field basis gives the actual signed coefficient on each channel. -/
theorem signedCoordinateBasis_mul_coeff (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) (i j l : Fin 3) :
    let b := signedCoordinateBasis sd e hu P hc ht
    b.repr (b i * b j) l = (signedCoefficient sd (e i) (e j) (e l) : ℚ) := by
  let b := signedCoordinateBasis sd e hu P hc ht
  have mul : b i * b j = ∑ t, (signedCoefficient sd (e i) (e j) (e t) : ℚ) • b t := by
    simpa only [b, signedCoordinateBasis_apply] using liftDimensionInField_mul sd e i j
  change b.repr (b i * b j) l = _
  rw [mul]
  simp [Finsupp.single_apply]

end CatLib.RankThree
