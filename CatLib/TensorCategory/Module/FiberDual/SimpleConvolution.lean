/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:01:36 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ConvolutionFiber
public import CatLib.TensorCategory.Module.SimpleTransport

/-! # Simplicity of the regular convolution module -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj
open FiniteFactorization ModuleInternalHom FiniteFiberFunctor FiniteTensorCategory
open scoped Classical CatLib.FiniteVectorSpaces
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u

namespace RightModules
variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : Mon C}

/-- Restriction along an isomorphism of algebras transports the regular module. -/
def changeRegular (e : A ≅ B) :
    regular B.X ≅ (TwoCategory.rightModulesEquivalence e).toFunctor.obj (regular A.X) := by
  refine Monad.Algebra.isoMk ((Mon.forget C).mapIso e.symm) ?_
  change e.inv.hom ▷ B.X ≫ A.X ◁ e.inv.hom ≫ μ[A.X] = μ[B.X] ≫ e.inv.hom
  rw [← Category.assoc,← MonoidalCategory.tensorHom_def]
  exact (IsMonHom.mul_hom e.inv.hom).symm

end RightModules

namespace FiniteModuleRep.Standard
attribute [local instance] tensor
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "P" => fiber k H
local notation "L" => Vec.line (P)

def lineIso : (convolutionPresentation k H).toFunctor.obj (L) ≅
    RightModules.regular (convolution k H).X :=
  let e := uniqueAlgebra (lineHom (P) (L)) (cofreeLine k H)
  (TwoCategory.rightModulesEquivalence e).toFunctor.mapIso (comparisonGeneratorIso (lineHom (P))) ≪≫
    (RightModules.changeRegular e).symm

theorem simple_convolution : Simple (RightModules.regular (convolution k H).X) := by
  let := simple_obj (convolutionPresentation k H).toFunctor (L)
  exact Simple.of_iso (lineIso k H).symm

end FiniteModuleRep.Standard
end CatLib
