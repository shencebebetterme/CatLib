module

public import CatLib.Models.Fibonacci.UnitaryModular
public import CatLib.Models.FiniteVectorSpaces.Fusion
public import CatLib.Models.FiniteVectorSpaces.Dimension
public import CatLib.Models.Ising.TambaraYamagami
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
#check CatLib.Ising.hilbertUMTC
#check CatLib.Ising.hilbertEquivalence

/-! ## Tambara–Yamagami fusion rules and associators -/

-- For a finite abelian group `A`, the extra label has dimension
-- `Real.sqrt (Fintype.card A)` and the table has global dimension `2 * (Fintype.card A : ℝ)`.
#check CatLib.TambaraYamagami.fpDim_eq
#check CatLib.TambaraYamagami.globalFPDim_eq

-- For a unit-normalized pairing, `fSymbol χ τ` satisfies the pentagon exactly when
-- `χ` is a symmetric nondegenerate bicharacter and `(Fintype.card A : k) * τ ^ 2 = 1`.
-- Both signs work for cyclic groups. The choice `cyclicTau 2 1` recovers the Ising associator.
#check CatLib.TambaraYamagami.pentagon_iff
#check CatLib.TambaraYamagami.cyclic_pentagon
#check CatLib.Ising.associator_eq_tambaraYamagami

/-! ## Further realizations by fusion tables -/

-- Even E₆ and the even part at level five realize `selfDualTable 1 0 2 0`
-- and `selfDualTable 1 1 1 0` respectively. Each of the five rank-three
-- models comes with a complex fusion category and a unitary tensor model.
#check CatLib.EvenE6.categoryTable_eq
#check CatLib.EvenSU2Five.category_table
#check CatLib.RankThree.unitaryRealization

-- The product recoupling gives a unitary realization of `Model.fibonacciSquared`.
#check CatLib.RankFour.FibonacciProduct.unitary_represents
