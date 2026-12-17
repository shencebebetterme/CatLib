/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:04:05 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ModuleParameters
public import CatLib.FusionCategory.Finiteness.MoritaParameters
public import CatLib.FusionCategory.Grading.CenterTowers

/-! # Ostrik's module parameters for the group-theoretical categories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite SemisimpleModuleModel
open DeligneTensorProduct TwistedGradedVec
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
  FusionCategory.reverseTensor FusionCategory.center FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Ostrik, Corollary 2.2. The double and the enveloping category
have the same indecomposable module parameters. -/
def moduleClassesCenter (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C] :
    Classes k (Center C) ≃ Classes k (FusionProduct k C Cᴹᵒᵖ) :=
  ofCenterEquivalence (HaveEquivalentCenters.refl k C).centerProduct.nonempty_linearBraidedEquivalence.some

variable {G : Type u} [Group G] [Finite G] {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
    (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)

/-- The subgroup parameters classify modules for any Morita partner of Vec_G^ω. -/
def TwistedGradedVec.moduleParameters {V : Type*} [Category.{u} V] [FusionCategory k V]
    (Z : LinearBraidedEquivalence k (Center V) (Center (TwistedGradedVec ω hω))) :
    Quotient (SubgroupDatum.conjugacy hω) ≃ Classes k V :=
  (SubgroupDatum.classification hω).trans (ofCenterEquivalence Z).symm

/-- Ostrik, Theorem 3.1, parametrization by twisted conjugacy classes. -/
def GroupTheoreticalCategory.moduleParameters :
    Quotient (SubgroupDatum.conjugacy hω) ≃ Classes k (GroupTheoreticalCategory hω H ψ hψ) :=
  TwistedGradedVec.moduleParameters hω (GroupTheoreticalCategory.centerEquivalence hω H ψ hψ)

end CatLib
