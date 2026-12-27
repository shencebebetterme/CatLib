/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:17:59 +08:00
-/
module

public import CatLib.Models.Fibonacci.UnitaryModular
public import CatLib.Models.Fibonacci.YangLee
public import CatLib.Models.FiniteVectorSpaces.Fusion
public import CatLib.Models.FiniteVectorSpaces.Dimension
public import CatLib.Models.Ising.UnitaryModular
public import CatLib.Models.RankTwo.Realizations
public import CatLib.Models.RankThree.UnitaryRealizations
public import CatLib.Models.RankFour.FibonacciProductUnitary
public import CatLib.Models.TambaraYamagami.Dimension

/-! # Concrete fusion categories and their fusion rules -/

/-! ## Vector spaces and representations -/

-- In `FGModuleCat k` the line `k` represents the only simple class.
-- Over an algebraically closed field, `fusionFPDim k V = Module.finrank k V`.
#check CatLib.FiniteVectorSpaces.symmetricFusionStructure
#check CatLib.FiniteVectorSpaces.line_iso_simple
#check CatLib.FiniteVectorSpaces.fusionFPDim_eq_finrank

-- In `FDRep ℂ (Equiv.Perm (Fin 3))` the trivial, standard and sign
-- representations give the table `RankThree.selfDualTable 1 0 1 0`.
#check CatLib.RepS3.category_table

/-! ## Fibonacci -/

-- The nontrivial simple satisfies `tauLine ⊗ tauLine ≅ (𝟙_ Category) ⊞ tauLine`.
-- Its class is the image of the generator under `K 1 ≃+* GrothendieckRing Category`.
#check CatLib.Fibonacci.Category
#check CatLib.Fibonacci.tauTensorTau
#check CatLib.RankTwo.fibonacci_realization

-- The ribbon trace gives the simple dimensions. In the vacuum and tau
-- basis the unnormalized matrix has `S tau tau = -1` and `S vacuum tau = dimension tau`.
#check CatLib.Fibonacci.trace_line
#check CatLib.Fibonacci.sMatrix_eq
#check CatLib.Fibonacci.modular

/-! ## Ising -/

-- The fermion squares to the unit and fixes the spin line.
-- The remaining product splits as `spin ⊗ spin ≅ 𝟙_ Category ⊞ fermion`.
#check CatLib.Ising.Category
#check CatLib.Ising.fermionTensorFermion
#check CatLib.Ising.fermionTensorSpin
#check CatLib.Ising.spinTensorSpin

-- In the order unit, fermion, spin, the categorical matrix satisfies
-- `S * S = (4 : ℂ) • (1 : Matrix Label Label ℂ)`.
#check CatLib.Ising.sMatrix_eq
#check CatLib.Ising.S_squared
#check CatLib.Ising.modular

/-! ## Unitary modular realizations -/

-- Equipping the graded spaces with Hilbert bases gives two instances of
-- `UMTC`. Forgetting the bases gives linear monoidal equivalences.
#check CatLib.Fibonacci.hilbertUMTC
#check CatLib.Fibonacci.hilbertEquivalence

-- Conjugate the symbols by any complex field endomorphism.
#check CatLib.Fibonacci.Conjugate.rigid
#check CatLib.Fibonacci.Conjugate.labels
#check CatLib.Fibonacci.Conjugate.tauTensorTau
#check CatLib.Fibonacci.Conjugate.modular
#check CatLib.Fibonacci.Conjugate.sMatrix_eq
#check CatLib.Fibonacci.Conjugate.normalized_sMatrix
#check CatLib.Fibonacci.Conjugate.twist_line
#check CatLib.Fibonacci.Conjugate.simple_dimension

-- The Yang–Lee dimensions rule out a unitary ribbon equivalence.
#check CatLib.Fibonacci.dimension_tau
#check CatLib.Fibonacci.twist_tau
#check CatLib.Fibonacci.Conjugate.yangLee_dimension
#check CatLib.Fibonacci.Conjugate.yangLee_twist
#check CatLib.Fibonacci.Conjugate.yangLee_not_unitary
#check CatLib.Ising.hilbertUMTC
#check CatLib.Ising.hilbertEquivalence

/-! ## Tambara–Yamagami fusion rules and associators -/

-- For a finite abelian group `A`, the extra label has dimension
-- `Real.sqrt (Fintype.card A)` and the table has global dimension `2 * (Fintype.card A : ℝ)`.
#check CatLib.TambaraYamagami.fpDim_eq
#check CatLib.TambaraYamagami.globalFPDim_eq

-- See `results.TambaraYamagami` for the categorical classification,
-- including both choices of sign and the Ising associator.

/-! ## Further realizations by fusion tables -/

-- Even E₆ and the even part at level five realize `selfDualTable 1 0 2 0`
-- and `selfDualTable 1 1 1 0` respectively. Each of the five rank-three
-- models comes with a complex fusion category and a unitary tensor model.
#check CatLib.EvenE6.categoryTable_eq
#check CatLib.EvenSU2Five.category_table
#check CatLib.RankThree.unitaryRealization

-- The product recoupling gives a unitary realization of `Model.fibonacciSquared`.
#check CatLib.RankFour.FibonacciProduct.unitary_represents
