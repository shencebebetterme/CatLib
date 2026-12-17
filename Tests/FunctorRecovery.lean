/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:25:42 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.FunctorRecovery

/-! Descent recovers tensor functors over `Repₖ(G)` up to monoidal natural isomorphism. -/

open CategoryTheory Limits CatLib Deequivariantization
noncomputable section

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {J : FDRep k G ⥤ Center C} {K : FDRep k G ⥤ Center D} {F : C ⥤ D}
    [J.Braided] [K.Braided] [F.Monoidal]
    [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C] [MonoidalLinear k C]
    [Abelian D] [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [MonoidalLinear k D]
    [J.Additive] [K.Additive] (s : CentralSquare J K F)

example : F ⋙ (centralRecovery K).functor ≅ (centralRecovery J).functor ⋙ s.reequivariantize :=
  s.recoveryIso

example [PreservesColimitsOfShape WalkingParallelPair F] :
    letI := moduleTensor J
    letI := moduleTensor K
    letI := action (J ⋙ Center.forget C)
    letI := action (K ⋙ Center.forget D)
    letI := tensorAction J
    letI := tensorAction K
    letI := centralRecoveryMonoidal J
    letI := centralRecoveryMonoidal K
    letI := s.reequivariantizeMonoidal
    s.recoveryIso.hom.IsMonoidal :=
  s.recoveryIso_monoidal

#print axioms CatLib.CentralMonObj.BaseChange.descentComparison
#print axioms CatLib.CentralMonObj.BaseChange.descentComparison_monoidal
#print axioms CatLib.CentralSquare.recoveryIso
#print axioms CatLib.CentralSquare.recoveryIso_monoidal
