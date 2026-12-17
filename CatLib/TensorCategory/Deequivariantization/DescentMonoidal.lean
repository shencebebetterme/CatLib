/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:57:01 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.ComparisonMonoidal
public import CatLib.TensorCategory.Deequivariantization.CentralTransport
public import CatLib.TensorCategory.Deequivariantization.Representation

/-! # Tensor descent and de-equivariantization

For a braided functor `J : Repₖ(G) ⥤ Z(C)`, the image of the regular
function algebra gives `C_A` its relative tensor product. Translations of
functions act by tensor autoequivalences. Equivariant free modules give
the tensor equivalence `C ≃ (C_A)ᴳ`.

See EGNO, *Tensor Categories*, §§4.15 and 8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

namespace GaloisAlgebra

variable (k : Type*) [Field k] {C G : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Group G] (A : Mon C) (ρ : G →* End A) [CentralMonObj A.X] [IsCentralAction A ρ]
  [RigidCategory C]

/-- The action by twisting scalars is both linear and monoidal. -/
@[instance_reducible] def tensorAction :
    letI := action A ρ
    TensorGroupAction k G (RightModules A.X) :=
  letI := action A ρ
  { toMonoidalGroupAction := monoidalAction A ρ
    linear := action_linear k A ρ }

variable [Fintype G] [NeZero (Fintype.card G : k)] [IsIso (canonicalMap A ρ)]
  [IsSplitMono η[A.X]]

/-- Descent for a central separable Galois algebra is a tensor equivalence
for the relative product `⊗_A` and the simultaneous semilinear action. -/
@[instance_reducible] def descentMonoidal (sep : IsSeparableAlgebraObject A.X) :
    letI := action A ρ
    letI := tensorAction k A ρ
    (descent k A ρ sep).functor.Monoidal :=
  comparisonMonoidal A ρ

end GaloisAlgebra

namespace Deequivariantization
open GaloisAlgebra FiniteGroupRepresentations

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
  [MonoidalCategory C] (J : FDRep k G ⥤ Center C) [J.Braided]

local notation "U" => (J ⋙ Center.forget C)
local notation "R" => (functionAlgebra k G)
local notation "t" => mapAction (U) (R) (rightTranslation k G)

/-- The half-braiding of `J(kᴳ)` makes its underlying algebra central. -/
@[instance_reducible] def centralStructure : CentralMonObj (algebra (U)).X :=
  mapCentralStructure J (R)

/-- Right translations act by central automorphisms of `J(kᴳ)`. -/
theorem translations_central :
    letI := centralStructure J
    IsCentralAction (algebra (U)) (t) :=
  mapAction_central J (R) (rightTranslation k G)

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
  [MonoidalLinear k C]

/-- The de-equivariantization has the tensor product over `U J(kᴳ)`. -/
@[instance_reducible] def moduleTensor : MonoidalCategory (Modules (U)) :=
  letI := centralStructure J
  CentralMonObj.monoidal

/-- The canonical tensor action on the de-equivariantization induced by
the right translations of the regular function algebra. -/
@[instance_reducible] def tensorAction :
    letI := moduleTensor J
    letI := action (U)
    TensorGroupAction k G (Modules (U)) :=
  letI := centralStructure J
  letI := translations_central J
  GaloisAlgebra.tensorAction k (algebra (U)) (t)

variable [NeZero (Fintype.card G : k)] [J.Additive]

/-- For a braided central functor, the equivalence `C ≃ (C_{J(kᴳ)})ᴳ` is
strong monoidal for the relative tensor product over the regular algebra. -/
@[instance_reducible] def centralRecoveryMonoidal :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    (centralRecovery J).functor.Monoidal :=
  letI := centralStructure J
  letI := translations_central J
  comparisonMonoidal (algebra (U)) (t)

end Deequivariantization
end CatLib
