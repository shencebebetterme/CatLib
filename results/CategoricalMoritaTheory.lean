module

public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.TensorCategory.Module.ModuleFunctorAdjoints
public import CatLib.TensorCategory.Module.AlgebraMorita
public import CatLib.FusionCategory.Center.EquivalentDimensions
public import CatLib.FusionCategory.Center.FullCenter

/-! # Dual categories and categorical Morita theory

`Fun_C(M,N)` has module functors as objects and equivariant natural transformations
as morphisms. The dual tensor category uses composition in the order `F ⊗ G = F ∘ G`.
-/

open CatLib

#check ModuleFunctor
#check ModuleFunctor.Hom
#check RightExactModuleFunctor
#check DualModuleCategory
#check AreCategoricallyMoritaEquivalent

/-! Evaluation on the regular module gives the equivalence
`Fun_C(C,M) ≌ M`, sending `F ↦ F(𝟙)` and `m ↦ (X ↦ X ⊙ m)`. -/

#check ModuleFunctor.regularEquivalence
#check ModuleFunctor.regularComparison

/-! For internal algebras, inverse bimodules implement an equivalence
`C_A ≌ C_B` by relative tensor product. -/

#check moduleEquivalenceOfBimodules
#check algebraMoritaEquivalent_iff

/-! The commutative full center represents central maps `UZ ⟶ A`.
A linear tensor equivalence of Drinfeld centers forces equality of the two base FP dimensions. -/

#check FullCenter.ofFusion
#check FullCenter.homEquiv
#check FullCenter.commAlgebra
#check FusionCenter.globalFPDim_of_center_equivalence
