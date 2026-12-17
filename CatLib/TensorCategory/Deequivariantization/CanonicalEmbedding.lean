/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:54:34 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.CentralEmbedding
public import CatLib.TensorCategory.Deequivariantization.Map
public import CatLib.TensorCategory.Equivariantization.RepBraided

/-! # The canonical copy of `Rep(G)` after descent

Write `Q : C ≌ (C_G)ᴳ` for free module descent. For a central functor
`J : Rep(G) ⥤ Z(C)`, the comparison `Z(Q) ∘ J ≅ (V ↦ V ⊙ 𝟙)` is monoidal
in the actual Drinfeld center. It takes the moving column
`δₓ ↦ ρ(x)v ⊗ δₓ` to the constant column indexed by `v` in the unit copower.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §§4.15 and 8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

namespace CentralMonObj

/-- Scalar linearity of the relative tensor product is detected after
precomposition by `M ⊗ N ⟶ M ⊗_A N`. -/
theorem monoidalLinear (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    (A : C) [MonObj A] [CentralMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)] :
    letI := monoidalPreadditive A
    MonoidalLinear k (RightModules A) := by
  let := monoidalPreadditive A
  let (X Y : RightModules A) : Epi (Functor.LaxMonoidal.μ (rightModuleMonad A).forget X Y) := by
    rw [forget_tensorator]; infer_instance
  exact monoidalLinearOfEpiTensorators (rightModuleMonad A).forget k

end CentralMonObj

namespace Deequivariantization
open EquivariantObject

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
    [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Linear k C]
    [MonoidalLinear k C] (J : FDRep k G ⥤ Center C) [J.Braided]

local notation "U" => (J ⋙ Center.forget C)
local notation "A" => Mon.X (algebra (U))
local notation "M" => Modules (U)

/-- The canonical central functor on the equivariantization of `C_G`.
Its representation coordinate is the finite copower of the regular module. -/
abbrev canonicalRep :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    FDRep k G ⥤ Center (Equivariant (U)) := by
  letI := centralStructure J
  letI := action (U)
  letI := tensorAction J
  letI := CentralMonObj.monoidalPreadditive (A)
  letI := CentralMonObj.monoidalLinear k (A)
  exact RegularRep.functor k G (M)

/-- The copower functor carries the flip of representations to the
canonical crossing in `Z((C_G)ᴳ)`. -/
@[instance_reducible] def canonicalRepBraided :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    (canonicalRep J).Braided := by
  letI := centralStructure J
  letI := action (U)
  letI := tensorAction J
  letI := CentralMonObj.monoidalPreadditive (A)
  letI := CentralMonObj.monoidalLinear k (A)
  exact RegularRep.functorBraided k G (M)

variable [NeZero (Fintype.card G : k)] [J.Additive] [J.Linear k]
local notation "Q" => CategoryTheory.Equivalence.functor (centralRecovery J)
local notation "K" => (J ⋙ FusionCenter.mapEquivalence (Q))

/-- The central comparison `Z(Q) ∘ J ≅ (V ↦ V ⊙ 𝟙)`. Its source is
the actual transport through the tensor equivalence `Q`. -/
def centralRecoveryIso :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    (K) ≅ canonicalRep J := by
  letI := centralStructure J
  letI := action (U)
  letI := tensorAction J
  letI := centralRecoveryMonoidal J
  letI := CentralMonObj.monoidalPreadditive (A)
  letI := CentralMonObj.monoidalLinear k (A)
  exact (recoveryRepFrame J).iso (RegularRep.frame k G (M))

/-- The comparison preserves the specified unit comparisons and tensorators. -/
theorem centralRecoveryIso_monoidal :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    letI := canonicalRepBraided J
    (centralRecoveryIso J).hom.IsMonoidal := by
  let := centralStructure J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  let := CentralMonObj.monoidalPreadditive (A)
  let := CentralMonObj.monoidalLinear k (A)
  exact RepFrame.iso_monoidal (recoveryRepFrame J) (RegularRep.frame k G (M))

/-- In the central comparison the column `δₓ ↦ ρ(x)v ⊗ δₓ` goes to
the canonical pure vector `v ⊙ id` of the unit copower. -/
@[reassoc] theorem moduleColumn_centralRecoveryIso (V : FDRep k G) (v : V) :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    moduleColumn (U) V v ≫ ((centralRecoveryIso J).hom.app V).f.hom =
      FiniteCopower.ι k V (𝟙_ (M)) v := by
  let := centralStructure J
  let := action (U)
  let := tensorAction J
  let := centralRecoveryMonoidal J
  let := CentralMonObj.monoidalPreadditive (A)
  let := CentralMonObj.monoidalLinear k (A)
  exact RepFrame.ι_iso_hom (recoveryRepFrame J) (RegularRep.frame k G (M)) V v

/-- Descent is a tensor equivalence over `Rep(G)` with the canonical
central functor on the recovered side. -/
def centralRecoverySquare :
    letI := moduleTensor J
    letI := action (U)
    letI := tensorAction J
    letI := centralRecoveryMonoidal J
    letI := canonicalRepBraided J
    CentralSquare J (canonicalRep J) (Q) := by
  letI := moduleTensor J
  letI := action (U)
  letI := tensorAction J
  letI := centralRecoveryMonoidal J
  letI := canonicalRepBraided J
  letI := centralRecoveryIso_monoidal J
  letI : (centralRecoveryIso J).symm.hom.IsMonoidal :=
    inferInstanceAs (centralRecoveryIso J).inv.IsMonoidal
  exact CentralSquare.ofEquivalence (centralRecoveryIso J).symm

end Deequivariantization
end CatLib
