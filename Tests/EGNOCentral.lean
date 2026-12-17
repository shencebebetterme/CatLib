/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:42:12 +08:00
-/
import CatLib.TensorCategory.Condensation.FreeCentral

/-! # EGNO 8.8.10 with the negative module product and original source braiding -/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.RightModules

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasCoequalizers C] (A : C) [MonObj A] [IsCommMonObj A]

noncomputable example :
    letI := negativeMonoidal A
    letI := negativeFreeMonoidal A
    CentralStructure (rightModuleMonad A).free :=
  freeCentralStructure A

example (X : C) (N : RightModules A) :
    letI := negativeMonoidal A
    let Z := (freeCentralStructure A).lift.obj X
    ((rightModuleMonad A).η.app X ▷ N.A ≫ negativeTensorQuotient A Z.1 N) ≫
        (Z.2.β N).hom.f =
      (β_ X N.A).hom ≫ N.A ◁ (rightModuleMonad A).η.app X ≫ negativeTensorQuotient A N Z.1 :=
  freeCentralStructure_crossing A X N

end

example (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]
    [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A] (e : (𝟙_ C ⟶ A) ≃ₗ[k] k) :
    letI := negativeMonoidal A
    letI := negativeFreeMonoidal A
    IsTensorFunctor k (rightModuleMonad A).free := by
  apply negativeFree_isTensorFunctor k A
  intro z
  exact zero_ne_one (e.symm.injective (z.eq_of_tgt _ _))

#print axioms CentralCondensation.centralInverseBalanced
#print axioms CentralCondensation.crossing_isIso
#print axioms CentralCondensation.inductionForgetIso_monoidal
#print axioms negativeFreeMonoidal
#print axioms freeCentralStructure
#print axioms freeCentralStructure_crossing
#print axioms negativeFree_isTensorFunctor
