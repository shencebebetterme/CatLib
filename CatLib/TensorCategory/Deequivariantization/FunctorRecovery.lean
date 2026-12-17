/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:25:13 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.DescentComparison
public import CatLib.TensorCategory.Deequivariantization.Map

/-!
# Naturality of de-equivariantization followed by equivariantization

For a central square over `Repₖ(G)`, the descent equivalences intertwine
`F : C ⥤ D` with `(F_G)ᴳ : (C_G)ᴳ ⥤ (D_G)ᴳ`. On an object `X`, the
comparison uses the given identification of regular algebras followed
by the tensorator `F(X) ⊗ F(kᴳ) ≅ F(X ⊗ kᴳ)`.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralSquare
open CategoryTheory Limits MonoidalCategory CategoricalGroupAction
open FiniteGroupRepresentations Deequivariantization
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G]
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {J : FDRep k G ⥤ Center C} {K : FDRep k G ⥤ Center D} {F : C ⥤ D}
    [J.Braided] [K.Braided] [F.Monoidal] (s : CentralSquare J K F)

local notation "U" => (J ⋙ Center.forget C)
local notation "V" => (K ⋙ Center.forget D)
local notation "R" => functionAlgebra k G
local notation "ρ" => GaloisAlgebra.mapAction (U) (R) (rightTranslation k G)
local notation "σ" => GaloisAlgebra.mapAction (V) (R) (rightTranslation k G)

/-- The induced functor `F_G : C_G ⥤ D_G` with its translation lineators. -/
def deequivariantizeFunctor :
    letI := action (U)
    letI := action (V)
    ModuleFunctor (Discrete G) (Modules (U)) (Modules (V)) := by
  letI := action (U)
  letI := action (V)
  exact { toFunctor := s.deequivariantize, linear := s.deequivariantizeLinear }

/-- Apply equivariantization to the induced functor `F_G`. -/
abbrev reequivariantize : Equivariant (U) ⥤ Equivariant (V) :=
  letI := action (U)
  letI := action (V)
  EquivariantObject.mapFunctor s.deequivariantizeFunctor

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C] [MonoidalLinear k C]
    [Abelian D] [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [MonoidalLinear k D]

/-- The free descent equivalences intertwine `F` with `(F_G)ᴳ`. -/
def recoveryIso [NeZero (Fintype.card G : k)] [J.Additive] [K.Additive] :
    F ⋙ (centralRecovery K).functor ≅ (centralRecovery J).functor ⋙ s.reequivariantize := by
  letI := centralStructure J
  letI := centralStructure K
  exact (s.baseChange (R)).descentComparison (ρ) (σ) (s.intertwines (R) (rightTranslation k G))

variable [PreservesColimitsOfShape WalkingParallelPair F]

/-- The tensorators on `(F_G)ᴳ` are the comparisons of relative tensor products. -/
@[instance_reducible] def reequivariantizeMonoidal :
    letI := moduleTensor J
    letI := moduleTensor K
    letI := action (U)
    letI := action (V)
    letI := tensorAction J
    letI := tensorAction K
    s.reequivariantize.Monoidal := by
  let := centralStructure J
  let := centralStructure K
  let := translations_central J
  let := translations_central K
  exact (s.baseChange (R)).onDescentMonoidal (ρ) (σ) (s.intertwines (R) (rightTranslation k G))

/-- Descent recovers tensor functors over `Repₖ(G)` up to monoidal natural isomorphism. -/
theorem recoveryIso_monoidal [NeZero (Fintype.card G : k)] [J.Additive] [K.Additive] :
    letI := moduleTensor J
    letI := moduleTensor K
    letI := action (U)
    letI := action (V)
    letI := tensorAction J
    letI := tensorAction K
    letI := centralRecoveryMonoidal J
    letI := centralRecoveryMonoidal K
    letI := s.reequivariantizeMonoidal
    s.recoveryIso.hom.IsMonoidal := by
  let := centralStructure J
  let := centralStructure K
  let := translations_central J
  let := translations_central K
  exact (s.baseChange (R)).descentComparison_monoidal (ρ) (σ)
    (s.intertwines (R) (rightTranslation k G))

end CatLib.CentralSquare
