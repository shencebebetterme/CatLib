/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:32:57 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciBraidings
public import CatLib.Classification.RankTwo.FibonacciModularClasses
public import CatLib.FusionCategory.Deligne.BraidedFactorization
public import CatLib.FusionCategory.Deligne.ModelEquivalence
public import CatLib.FusionCategory.Deligne.ModelRibbon
public import CatLib.FusionCategory.Deligne.Nondegenerate
public import CatLib.FusionCategory.Deligne.Swap
public import CatLib.FusionCategory.Dimension.Factorization
public import CatLib.FusionCategory.Fibonacci.CentralFactor
public import CatLib.FusionCategory.Fibonacci.Factors
public import CatLib.FusionCategory.Fibonacci.TensorFactor
public import CatLib.Modular.MugerCriterion
public import CatLib.Modular.FactorTwists
public import CatLib.TensorCategory.CentralizerFunctor

/-! # Decomposing the square of the Fibonacci rule

Every tensor realization splits without any initial pivot or braiding.
For any braiding, the two distinguished subcategories centralize each
other. The product description then supplies a ribbon and proves
nondegeneracy. The pivotal and ribbon structures are unique.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.SquareFactors
open CategoryTheory MonoidalCategory ClosedSimpleClasses DeligneTensorProduct
open RankFour FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (P : SquareFactors C)

/-- Transport the numbering through a linear tensor equivalence. -/
def map {D : Type*} [CategoryTheory.Category.{_} D] [FusionCategory ℂ D]
    [Fintype (SimpleClass D)] (E : C ≌ D) [E.functor.Monoidal] [E.functor.Additive]
    [E.functor.Linear ℂ] : SquareFactors D :=
  ⟨_, (categoryTable_of_equivalence E P.index).trans P.table⟩

include P in
theorem tensor_model :
    ∃ (A : Type 1) (_ : CategoryTheory.Category.{0} A) (_ : FusionCategory ℂ A)
      (_ : Fintype (SimpleClass A)) (_ : SquareFactors A),
      TensorCategory.IsTensorEquivalent ℂ C A := by
  obtain ⟨A,c,f,E,l,⟨m⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let a : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  let t := SimpleClass.fintype ℂ A
  exact ⟨A,c,f,t,P.map E,(TensorCategory.isTensorEquivalent_iff ℂ C A).mpr ⟨E,m,a,l⟩⟩

include P in
theorem braided_model [BraidedCategory C] :
    ∃ (A : Type 1) (_ : CategoryTheory.Category.{0} A) (_ : BraidedFusionCategory ℂ A)
      (_ : Fintype (SimpleClass A)) (_ : SquareFactors A),
      TensorCategory.IsBraidedEquivalent ℂ C A := by
  obtain ⟨A,c,f,⟨e⟩⟩ := BraidedFusionCategory.exists_standard_model ℂ C
  let t := SimpleClass.fintype ℂ A
  exact ⟨A,c,f,t,P.map e.symm.equiv,
    (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C A).mpr ⟨e.symm⟩⟩

abbrev left : Numbering P.first.Category := P.fibonacci 1 (.inl rfl)
abbrev right : Numbering P.second.Category := P.fibonacci 2 (.inr rfl)

section Standard
variable {A : Type 1} [CategoryTheory.Category.{0} A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] (V : SquareFactors A)

/-- Monoidal factorization, independent of a choice of braiding. -/
theorem tensor_product :
    TensorCategory.IsTensorEquivalent ℂ (FusionProduct ℂ V.first.Category V.second.Category) A := by
  apply V.exact_pair.fibonacci_equivalence V.left
  intro i j l
  obtain ⟨i,rfl⟩ := V.index.surjective i
  obtain ⟨j,rfl⟩ := V.index.surjective j
  obtain ⟨l,rfl⟩ := V.index.surjective l
  change categoryTable ℂ V.index i j l = categoryTable ℂ V.index j i l
  rw [V.table]
  exact (by decide : ∀ i j l, Model.fibonacciSquared.table i j l =
    Model.fibonacciSquared.table j i l) i j l

include V in
private theorem braiding_standard : Nonempty (BraidedCategory A) := by
  obtain ⟨a⟩ := V.left.exists_braiding
  obtain ⟨b⟩ := V.right.exists_braiding
  obtain ⟨E,m,_,_⟩ := (TensorCategory.isTensorEquivalent_iff ℂ _ _).mp V.tensor_product.symm
  exact ⟨BraidedCategory.ofFullyFaithful E.functor⟩

section Braided
variable [BraidedCategory A]

theorem braided_product :
    TensorCategory.IsBraidedEquivalent ℂ (FusionProduct ℂ V.first.Category V.second.Category) A := by
  let := BraidedFusionCategory.ofExisting ℂ A
  have h := V.exact_pair
  exact (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ⟨h.braidedEquivalence (disjoint_fibonacci V.left h.2)⟩

include V in
private theorem ribbon_standard : Nonempty (RibbonStructure A) := by
  let := BraidedFusionCategory.ofExisting ℂ A
  let := ExactFactorization.subBraided V.first
  let := ExactFactorization.subBraided V.second
  let r := productRibbon ℂ V.left.ribbon.some V.right.ribbon.some
  obtain ⟨E,m,_,_⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ _ _).mp V.braided_product.symm
  exact ⟨r.pullback E.functor⟩

include V in
private theorem nondegenerate_standard : IsMugerNondegenerate A := by
  let := BraidedFusionCategory.ofExisting ℂ A
  let := ExactFactorization.subBraided V.first
  let := ExactFactorization.subBraided V.second
  rw [← hasTrivialMugerCenter_iff_isMugerNondegenerate,
    ← V.braided_product.hasTrivialMugerCenter_iff,hasTrivialMugerCenter_iff_isMugerNondegenerate]
  exact fusionProduct_nondegenerate ℂ _ _ V.left.nondegenerate V.right.nondegenerate

end Braided
end Standard

include P in
theorem braiding : Nonempty (BraidedCategory C) := by
  obtain ⟨A,c,f,t,Q,h⟩ := P.tensor_model
  obtain ⟨b⟩ := Q.braiding_standard
  obtain ⟨E,m,_,_⟩ := (TensorCategory.isTensorEquivalent_iff ℂ _ _).mp h
  exact ⟨BraidedCategory.ofFullyFaithful E.functor⟩

section Braided
variable [BraidedCategory C]

include P in
theorem ribbon : Nonempty (RibbonStructure C) := by
  obtain ⟨A,c,f,t,Q,h⟩ := P.braided_model
  obtain ⟨r⟩ := Q.ribbon_standard
  obtain ⟨E,m,_,_⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ _ _).mp h
  exact ⟨r.pullback E.functor⟩

include P in
theorem nondegenerate : IsMugerNondegenerate C := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨A,c,f,t,Q,h⟩ := P.braided_model
  rw [← hasTrivialMugerCenter_iff_isMugerNondegenerate,h.hasTrivialMugerCenter_iff,
    hasTrivialMugerCenter_iff_isMugerNondegenerate]
  exact Q.nondegenerate_standard

include P in
theorem modular (r : RibbonStructure C) : r.IsModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact r.isModular_iff_isMugerNondegenerate.mpr P.nondegenerate

include P in
theorem uniqueRibbon : Subsingleton (RibbonStructure C) := by
  let := P.uniquePivot
  exact RibbonStructure.subsingleton_of_unique_pivot C

theorem factor_twist (r : RibbonStructure C) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    twistScalar ℂ ((P.factor a ha).restrictRibbon r) ((P.fibonacci a ha).label 1) =
      twistScalar ℂ r (P.index a) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  rw [← Transitive.factor_twist,P.generator]

end Braided

include P in
theorem spherical : AdmitsSphericalStructure C := by
  obtain ⟨b⟩ := P.braiding
  obtain ⟨r⟩ := P.ribbon
  exact ⟨r.toBraidingTwist.toPivotal,r.isSpherical⟩

/-- The two intrinsic dimensions multiply, even in a tensor realization
for which no pivotal structure was specified. -/
theorem globalDim :
    TensorCategory.globalDim ℂ C =
      TensorCategory.globalDim ℂ P.first.Category * TensorCategory.globalDim ℂ P.second.Category := by
  obtain ⟨p,_⟩ := P.spherical
  rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ),
    FusionCategory.intrinsicDim_eq ℂ P.first.Category (simpleDoubleDualIso ℂ),
    FusionCategory.intrinsicDim_eq ℂ P.second.Category (simpleDoubleDualIso ℂ)]
  exact P.exact_pair.categoricalDim_mul p _ _ _

end CatLib.Fibonacci.SquareFactors
