/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:23:32 +08:00
-/
import CatLib.FusionCategory.Dimension.MugerDecomposition

noncomputable section
open CategoryTheory MonoidalCategory CatLib
universe u
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory productBraiding
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
  (nd : IsMugerNondegenerate S.Category)

local notation "T" => DeligneTensorProduct.ofMultifusion k S.Category S.centralizer.Category

example : S.DecompositionProduct nd T ≌ C := S.braidedDecomposition nd T
example : (S.braidedDecomposition nd T).functor.Braided := inferInstance
example : (S.braidedDecomposition nd T).inverse.Braided := inferInstance
example : (S.decompositionExterior nd T).Braided := S.decompositionExteriorBraided nd T
example (a : S.Category) (b : S.centralizer.Category) :
    (S.braidedDecomposition nd T).functor.obj ((S.decompositionExterior nd T).obj (a,b)) ≅ a.obj ⊗ b.obj :=
  (S.decompositionIso nd T).app (a,b)
example : S.fpDim * S.centralizer.fpDim = fusionGlobalFPDim (C := C) k :=
  S.fpDim_mul_centralizer_of_nondegenerate nd
example : S.centralizer.centralizer = S ⊔ (⊤ : ClosedSimpleClasses k C).centralizer :=
  S.doubleCentralizer_of_nondegenerate nd

#print axioms CatLib.ClosedSimpleClasses.supportedCenterAdjunction
#print axioms CatLib.ClosedSimpleClasses.braidedDecomposition
#print axioms CatLib.ClosedSimpleClasses.decompositionExteriorBraided
#print axioms CatLib.ClosedSimpleClasses.fpDim_mul_centralizer_of_nondegenerate
#print axioms CatLib.ClosedSimpleClasses.doubleCentralizer_of_nondegenerate
