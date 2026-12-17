/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:49:16 +08:00
-/
import CatLib.TwoCategory.Local.TwoVect.Comparison
import CatLib.TwoCategory.Local.TwoVect.Lineator
import CatLib.TwoCategory.Local.TwoVect.Examples
import CatLib.TwoCategory.Local.TwoVect.Finite
import CatLib.Models.Fibonacci.Fusion
import CatLib.Models.SuperVectorSpaces

/-! Local module clients on both sides of the Deligne comparison. -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TwoCategory TwoVect

namespace TwoVectLocalTests
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

example (P : InternalModule A) (s : ModuleBraiding A.carrier P.external.carrier) :
    P.holonomyEquiv (P.holonomyEquiv.symm s) = s :=
  P.holonomyEquiv.apply_symm_apply _

example (N : BraidedModCat.{u,u+1} k A.carrier) :
    Bicategory.Equivalence (LocalModule.internalize N).external N :=
  LocalModule.externalInternalize N

example (P Q : LocalModule A) (f : P ⟶ Q) : LocalModule.GlobalPreserves P Q f.obj :=
  LocalModule.global_square P Q f

example (P Q : LocalModule A) (f g : P ⟶ Q) (η : f ⟶ g) :
    f.obj ⟶ g.obj := η.hom

section Finite
variable [CharZero k] [RigidCategory A.carrier] [MonoidalPreadditive A.carrier]
    [IsMultifusionCategory k A.carrier]

example : LocallyFiniteSemisimple k (LocalModule A) := inferInstance
example : HasAdjoints (LocalModule A) := inferInstance
example : SimpleObject (LocalModule.regular (A := A)) ↔ Simple (𝟙_ A.carrier) :=
  LocalModule.simple_regular_iff

end Finite

def fib := AlgebraObject.ofMultifusion ℂ Fibonacci.Category
def fibBraiding : fib.Braiding := AlgebraObject.ofMultifusionBraiding ℂ Fibonacci.Category

/-- The actual multiplication 1-cell is the action of a Fibonacci local module. -/
def fibLocal : fib.LocalModules fibBraiding := fib.regularLocal fibBraiding

example :
    letI := fib.braidingEquiv fibBraiding
    fibLocal.base.act = fib.algebra.mul := rfl

theorem fib_pair (X Y : fib.toMonoidal.base) :
    letI := fib.braidingEquiv fibBraiding
    fibLocal.holonomy.val.hom.hom.app ((deligne fib.base fib.base).tensor.obj.obj (X,Y)) =
      (doubleBraiding X Y).hom :=
  fib.regularLocal_app fibBraiding X Y

theorem super_pair (X Y : SVec ℂ) :
    (BraidedModCat.regular ℂ (SVec ℂ)).σ X Y = 𝟙 _ :=
  centralizes_of_symmetric X Y

end TwoVectLocalTests

#print axioms rightPresentation
#print axioms ActionIso.rightAssoc_eq
#print axioms ActionIso.induced_left
#print axioms ActionIso.laws_iff
#print axioms actionBraidingEquiv
#print axioms ActionIso.pullback_laws
#print axioms BraidedModCat.bicategory
#print axioms BraidedModCat.forgetFullyFaithful
#print axioms BraidedModCat.regular
#print axioms InternalModule.automorphismEquiv
#print axioms InternalModule.holonomyEquiv
#print axioms LocalModule.external_σ
#print axioms LocalModule.globalPreserves_iff
#print axioms LocalModule.global_square
#print axioms LocalModule.externalInternalize
#print axioms LocalModule.biequivalence
#print axioms AlgebraObject.localBiequivalence
#print axioms LocalModule.locallyFiniteSemisimple
#print axioms LocalModule.hasAdjoints
#print axioms LocalModule.simple_regular_iff
#print axioms LocalModule.regularFusion
#print axioms InternalModule.identity_holonomy_iff
#print axioms LocalModule.ofSymmetric
#print axioms AlgebraObject.regularLocal
#print axioms AlgebraObject.regularLocal_app
#print axioms TwoVectLocalTests.fib_pair
#print axioms TwoVectLocalTests.super_pair
