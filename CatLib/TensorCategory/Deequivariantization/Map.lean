/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:52:18 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralSquare
public import CatLib.TensorCategory.Deequivariantization.DescentMonoidal

/-! # De-equivariantization of tensor functors over `Repₖ(G)`

For a tensor functor `F : C ⥤ D` respecting the specified central copies
of `Repₖ(G)`, the induced functor on de-equivariantizations is equivariant
for the translation actions. When `F` preserves coequalizers it is strong
monoidal with monoidal lineators. A tensor equivalence over `Repₖ(G)`
therefore induces an equivariant tensor equivalence.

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

/-- The functor `F_G : C_G ⥤ D_G` has underlying objects `F(M)` and
action restricted along the given comparison at `kᴳ`. -/
abbrev deequivariantize : Modules (U) ⥤ Modules (V) :=
  letI := centralStructure J
  letI := centralStructure K
  (s.baseChange (R)).functor

/-- Equivariance of `F_G` under right translations of functions. -/
@[instance_reducible] def deequivariantizeLinear :
    letI := action (U)
    letI := action (V)
    s.deequivariantize.LeftLinear (Discrete G) :=
  letI := centralStructure J
  letI := centralStructure K
  (s.baseChange (R)).leftLinear (ρ) (σ) (s.intertwines (R) (rightTranslation k G))

/-- A tensor equivalence over `Rep(G)` gives an equivalence of categories
with `G`-action. The underlying functor is `F_G`. -/
def deequivariantizeEquivalence [F.IsEquivalence] :
    letI := action (U)
    letI := action (V)
    ModuleEquivalence (Discrete G) (Modules (U)) (Modules (V)) := by
  letI := action (U)
  letI := action (V)
  exact { toFunctor := s.deequivariantize, linear := s.deequivariantizeLinear }

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C] [MonoidalLinear k C]
    [Abelian D] [MonoidalPreadditive D] [RigidCategory D] [Linear k D] [MonoidalLinear k D]
    [PreservesColimitsOfShape WalkingParallelPair F]

/-- The induced functor preserves relative tensor products by the canonical
comparison of the two balancing diagrams. -/
@[instance_reducible] def deequivariantizeMonoidal :
    letI := moduleTensor J
    letI := moduleTensor K
    s.deequivariantize.Monoidal := by
  letI := centralStructure J
  letI := centralStructure K
  exact (s.baseChange (R)).monoidal

/-- The lineators `S_g ∘ F_G ≅ F_G ∘ T_g` are monoidal for the induced tensorators. -/
theorem deequivariantize_lineator_monoidal (g : G) :
    letI := moduleTensor J
    letI := moduleTensor K
    letI := action (U)
    letI := action (V)
    letI := tensorAction J
    letI := tensorAction K
    letI := s.deequivariantizeLinear
    letI := s.deequivariantizeMonoidal
    (lineatorIso s.deequivariantize g).hom.IsMonoidal := by
  let := centralStructure J
  let := centralStructure K
  let := translations_central J
  let := translations_central K
  exact (s.baseChange (R)).lineator_monoidal (ρ) (σ)
    (s.intertwines (R) (rightTranslation k G)) g

end CatLib.CentralSquare
