import books.Etingof_Tensor_Categories.Etingof_Tensor_Categories

/-!
# Checks for results recovered in the source and erratum comparison

These use only the book import. In particular the two integrality results
separate the hypothesis on the global dimension from that on a single object.
-/

open CategoryTheory CatLib

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

example (h : IsWeaklyIntegralFusion (C := C) k) {X : C} (hx : adjointSubcategory ⊤ X) :
    ∃ n : ℤ, fusionFPDim k X = n :=
  (integralClasses_iff k X).mp (h.adjoint_le_integral k X hx)

example {X : C} (h : ∃ n : ℤ, fusionFPDim k X = n) (i : SimpleClass C)
    (f : i.rep ⟶ X) (hf : f ≠ 0) : ∃ n : ℤ, fusionFPDim k i.rep = n :=
  (integralClasses_iff k X).mpr h i ⟨f, hf⟩

end

open scoped CatLib.FiniteGroupRepresentations in
example (G : Type) [Group G] [Finite G] : IsPseudoUnitary (FDRep ℂ G) :=
  FiniteGroupRepresentations.pseudoUnitary G

-- The exceptional line has dimension √2 for the two-element group.
example {k : Type} [Field k] [IsAlgClosed k] (χ : ZMod 2 → ZMod 2 → kˣ)
    (τ : k) [TambaraYamagami.IsParameterPair χ τ] :
    IsWeaklyIntegralFusion (C := TambaraYamagami.Category χ τ) k ∧
      ¬ IsIntegralFusion (C := TambaraYamagami.Category χ τ) k := by
  rw [TambaraYamagami.weaklyIntegral_not_integral_iff, ZMod.card]
  norm_num

#print axioms PositiveModuleBasis.irreducible_and_finite_of_indecomposable
#print axioms EquivariantObject.simpleUnit_iff_transitive
#print axioms EquivariantObject.isTensorCategory_iff_transitive
#print axioms CrossedProduct.singleTensorSingleIso
#print axioms antipode_sq_of_cocomm
#print axioms MulOpposite.hopfAlgebraOpCop
#print axioms MulOpposite.antipodeEquivOpCop
#print axioms MulOpposite.cooppositeEquivOp
#print axioms MulOpposite.hopfAlgebra
#print axioms MulOpposite.antipode_bijective
#print axioms Bialgebra.IsPrimitiveElem.pow_char
#print axioms TaftGenerators.integrals
#print axioms ModuleInternalHom.matrixModuleEquivalence
#print axioms FiniteFunctions.quasitriangular_iff_commutative
#print axioms CoquasitriangularStructure.leftCrossing_tmul
#print axioms YetterDrinfeld.BraidedHopfAlgebra.nicholsIdeal_isGreatest
#print axioms Bimodule.ext_subsingleton_of_separable
#print axioms FiniteGroupRepresentations.pseudoUnitary
#print axioms TambaraYamagami.weaklyIntegral_not_integral_iff
#print axioms integralClasses_iff
#print axioms IsWeaklyIntegralFusion.adjoint_le_integral
#print axioms IsMultifusionQuotient.solvable
#print axioms IsWeaklyGroupTheoreticalFusion.weaklyIntegral
#print axioms symmetricPower_quotient
#print axioms antisymmetrizer_quotient
#print axioms TensorFunctor.inducedUnit_commutative_of_braided
#print axioms FiniteVectorSpaces.length_tensorPower
#print axioms FiniteVectorSpaces.subexponentialGrowth
#print axioms Isocategorical.card_eq
