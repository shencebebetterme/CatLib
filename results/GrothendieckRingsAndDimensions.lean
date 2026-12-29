/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:17:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GrothendieckBiproduct
public import CatLib.CategoryTheory.Monoidal.GrothendieckFaithful
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.MultifusionRing
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.TensorCategory.FiniteTensor

/-! # Grothendieck rings and Frobenius–Perron dimensions

The inputs here are objects, functors and categories. For the theory
starting with a based ring or a multiplication table, see `results.FusionRings`.
-/

/-! ## Classes of objects and the ring presentation -/

-- The group has coordinates `SimpleClass C →₀ ℤ`. The ring presentation
-- starts with generators `of X` for objects of an abelian monoidal category.
#check CatLib.GrothendieckGroup
#check CatLib.GrothendieckRing
#check CatLib.GrothendieckRing.of

-- Isomorphic objects have equal classes. A short exact sequence gives
-- `[X₂] = [X₁] + [X₃]`, and tensor product gives `[X ⊗ Y] = [X] * [Y]`.
#check CatLib.GrothendieckRing.of_iso
#check CatLib.GrothendieckRing.of_shortExact
#check CatLib.GrothendieckRing.of_biproduct
#check CatLib.GrothendieckRing.of_tensor

-- An invariant respecting these relations and the unit extends to a ring map.
-- For the character of type-one modules, see `results.HopfAndQuantumGroups`.
#check CatLib.GrothendieckRing.lift
#check CatLib.GrothendieckRing.lift_of
#check CatLib.GrothendieckRing.map_injective_of_full
#check CatLib.GrothendieckRing.mapEquiv

/-! ## Simple classes and numbered tables -/

-- Row `i`, column `j` of left multiplication by `X` has entry
-- `Module.finrank k (i.rep ⟶ X ⊗ j.rep)`. For split simples it counts copies of `i`.
#check CatLib.fusionMultiplicity
#check CatLib.fusionMatrix
#check CatLib.fusionMatrix_tensor
#check CatLib.fusionMatrix_rightDual

-- In the regular matrix algebra the simple classes form a distinguished basis.
-- The multifusion and fusion cases differ in the decomposition of the unit.
#check CatLib.fusionClassBasis_mul_coeff
#check CatLib.multifusionBasedRingData_isMultifusion
#check CatLib.fusionBasedRingData_isFusion

-- A numbering `e : Fin n ≃ SimpleClass C` gives the table and a ring
-- isomorphism carrying its basis to the corresponding classes of objects.
#check CatLib.categoryTable
#check CatLib.categoryTable_laws
#check CatLib.categoryTableRingEquiv

-- Categorification requires a basis-preserving identification.
-- For fixed `C` this is equivalent to matching the table up to relabeling.
#check CatLib.Categorification
#check CatLib.categorification_iff_isomorphic
#check CatLib.FusionTable.Realization

/-! ## Dimension on objects and subcategories -/

-- Over an algebraically closed field, `fusionFPDim k X` is the spectral radius
-- of the fusion matrix. It extends uniquely as a character nonnegative on simples.
#check CatLib.fusionFPDim
#check CatLib.fusionFPCharacter
#check CatLib.fusionFPDim_unique
#check CatLib.fusionFPDim_tensor
#check CatLib.fusionFPDim_map

-- The global dimension is `∑ i, fusionFPDim k i.rep ^ 2`.
-- It agrees with the numbered table and grows strictly under proper inclusion.
#check CatLib.fusionGlobalFPDim
#check CatLib.categoryTable_globalFPDim
#check CatLib.ClosedSimpleClasses.strictMono_fpDim

-- For a finite tensor category the summand is instead `d i.rep * d (P.obj i)`,
-- where `P.obj i` is a projective cover. Both definitions agree in the fusion case.
#check CatLib.SimpleProjectiveCovers.tensorMatrix
#check CatLib.SimpleProjectiveCovers.categoryFPDim
#check CatLib.finiteTensorFPDim_eq_fusionFPDim
#check CatLib.finiteTensorGlobalFPDim_eq_fusionGlobalFPDim

/-! ## Integrality -/

-- Integrality concerns every object. Weak integrality concerns the global dimension.
-- In the latter case a simple has dimension `Real.sqrt n` for some positive `n`.
#check CatLib.IsIntegralFusion
#check CatLib.IsWeaklyIntegralFusion
#check CatLib.IsWeaklyIntegralFusion.simple_fpDim_sqrt

-- Square classes give a faithful grading. Odd integral global dimension
-- already forces every object to have integral FP dimension.
#check CatLib.IsWeaklyIntegralFusion.exists_squareClassGrading
#check CatLib.isIntegralFusion_of_odd_globalFPDim
