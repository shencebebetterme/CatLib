import CatLib.FusionCategory.Sphericalization.Equivariantization

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
open CatLib.SphericalCover CatLib.FusionCenter.CanonicalCover

attribute [local instance] CategoricalGroupAction.trivial
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]

example : Cover k C ≌ EquivariantObject CoverGroup C := equivariantizationEquivalence k C
example :
    letI := CanonicalCover.monoidal (C := C) k
    letI := tensorAction k C
    (equivariantizationEquivalence k C).functor.Monoidal := equivariantizationMonoidal k C

example : Fintype.card CoverGroup = 2 := by decide

#print axioms SphericalCover.squareMonoidalAction
#print axioms SphericalCover.squareEquivalence
#print axioms CanonicalCover.equivariantizationMonoidal
#print axioms CanonicalCover.equivariantizationLinear
#print axioms CanonicalCover.equivariantizationForgetIso
