/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:45:45 +08:00
-/
module

public import CatLib.Models.TambaraYamagami
public import CatLib.Models.Ising.TambaraYamagami

/-! # Classification of Tambara–Yamagami categories

Write `L a` for the line indexed by `a : A` and `M` for the extra simple.
The group operation is written additively. The classification is over a field
`k` with split simple objects, in particular over an algebraically closed field.
-/

/-! ## The classification and its equivalence relation -/

-- A labeling with the given fusion multiplicities forces `a + b = b + a`.
-- Over an algebraically closed field it yields a linear strong monoidal
-- equivalence `C ≌ TY(A,χ,τ)`. Splitness suffices over other fields.
#check CatLib.TambaraYamagami.add_comm_of_fusion
#check CatLib.TambaraYamagami.commutativeGroupOfFusion
#check CatLib.TambaraYamagami.classification
#check CatLib.TambaraYamagami.classification_of_split

-- A pointed neutral component and a single odd simple suffice to recover
-- the labels and the fusion rules for a grading by the group of order two.
#check CatLib.TambaraYamagami.exists_labels_of_grading
#check CatLib.TambaraYamagami.classification_of_grading
#check CatLib.TambaraYamagami.classification_with_group
#check CatLib.TambaraYamagami.exists_parity_grading
#check CatLib.TambaraYamagami.exists_spherical_dimension

-- Marked categorifications preserve every numbered simple. The complete
-- pair then survives, equivalently a symmetric self-duality and a sign.
#check CatLib.TambaraYamagami.markedEquiv
#check CatLib.TambaraYamagami.nonempty_categorification_iff
#check CatLib.TambaraYamagami.categorification_classification

-- An equivalence exists exactly when `σ = τ` and some `e : A ≃+ B`
-- satisfies `ψ (e a) (e b) = χ a b`. The isometry acts by relabeling lines.
#check CatLib.TambaraYamagami.ParameterIso
#check CatLib.TambaraYamagami.ParameterIso.equivalence
#check CatLib.TambaraYamagami.ParameterIso.equivalenceLine
#check CatLib.TambaraYamagami.equivalent_iff
#check CatLib.TambaraYamagami.resizedParameterIso
#check CatLib.TambaraYamagami.equivalent_of_presentations_iff

/-! ## Construction and tensor products -/

-- A symmetric nondegenerate bicharacter `χ` and `|A| * τ ^ 2 = 1`
-- specify the Fourier block `F(M,M,M;M)[x,y] = τ * χ(x,y)⁻¹`.
#check CatLib.TambaraYamagami.Label
#check CatLib.TambaraYamagami.fusion
#check CatLib.TambaraYamagami.IsParameterPair
#check CatLib.TambaraYamagami.fSymbol
#check CatLib.TambaraYamagami.pentagon_iff
#check CatLib.TambaraYamagami.fourier_rows

-- The inverse uses `χ⁻¹`. The actual category consists of finite graded
-- vector spaces with dual labels `L (-a)` and `M`.
#check CatLib.TambaraYamagami.recoupling
#check CatLib.TambaraYamagami.Category
#check CatLib.TambaraYamagami.linePairing
#check CatLib.TambaraYamagami.fusionStructure
#check CatLib.TambaraYamagami.simpleEquiv

-- These are isomorphisms `L a ⊗ L b ≅ L (a+b)`, `L a ⊗ M ≅ M ≅ M ⊗ L a`
-- and `M ⊗ M ≅ ⨁ a, L a`.
#check CatLib.TambaraYamagami.groupTensorGroup
#check CatLib.TambaraYamagami.groupTensorDuality
#check CatLib.TambaraYamagami.dualityTensorGroup
#check CatLib.TambaraYamagami.dualityTensorDuality

-- The rank is `|A| + 1`. Over an algebraically closed field the dimensions
-- are `1` and `√|A|`, with global Frobenius–Perron dimension `2 * |A|`.
#check CatLib.TambaraYamagami.rank
#check CatLib.TambaraYamagami.line_fpDim
#check CatLib.TambaraYamagami.fpDim_eq_sum
#check CatLib.TambaraYamagami.globalFPDim

/-! ## From a category to the parameters -/

-- Transport the tensor product to graded spaces. Read the associator on
-- simple lines, then rescale trivalent bases to get the unique pair for
-- the fixed labeling. Every linear monoidal equivalence induces such a
-- gauge after a permutation of the labels.
#check CatLib.TambaraYamagami.presentationOfFusion
#check CatLib.FusionMultiplicity.Rules.Associativity.symbol_pentagon
#check CatLib.TambaraYamagami.IsFusionSystem.normalForm
#check CatLib.TambaraYamagami.isFusionSystem_iff_existsUnique
#check CatLib.FusionMultiplicity.Rules.Recoupling.exists_gauge

-- For `A = ZMod n`, the standard pairing and either sign `τ = ±1/√n`
-- give examples. At `n = 2` the positive sign recovers the Ising associator.
#check CatLib.TambaraYamagami.cyclicBicharacter
#check CatLib.TambaraYamagami.cyclicTau
#check CatLib.TambaraYamagami.cyclic_pentagon
#check CatLib.Ising.associator_eq_tambaraYamagami
