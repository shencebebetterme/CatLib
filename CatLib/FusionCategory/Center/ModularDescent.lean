/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:31:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.ModularOperators
public import CatLib.Modular.CongruenceDescent
public import CatLib.Modular.RibbonTwistLevel

/-! # The principal congruence kernel of the canonical center representation -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection
open scoped Classical MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "V" => EuclideanSpace ℂ L

/-- The integral action of the normalized Hopf matrix and inverse twist. -/
def centerModularRepresentation : SL(2,ℤ) →* (V ≃ₗᵢ[ℂ] V) :=
  (exists_center_modular_representation p hs r ht).choose

/-- The congruence kernel assertion of Ng–Schauenburg, Theorem 6.7,
at the least common period of the twists. -/
def CenterCongruenceKernel : Prop :=
  CongruenceSubgroup.Gamma (ribbonTwistLevel r) ≤ (centerModularRepresentation p hs r ht).ker

/-- The Galois symmetry of the twists of Hopf-link labels, Dong–Lin–Ng (4.6). -/
def CenterSquaredTwistSymmetry : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (i j : L),
    σ.toRingHom.comp (hopfLinkCharacter r i) = hopfLinkCharacter r j →
    σ (σ (twistScalar ℂ r i)) = twistScalar ℂ r j

/-- Taking the quotient by the principal congruence subgroup produces the
finite action on the same simple basis. -/
def centerCongruenceMatricesOfKernel (kernel : CenterCongruenceKernel p hs r ht) :
    CongruenceMatrices (N := ribbonTwistLevel r) (fun i => (twistScalar ℂ r i)⁻¹) (centerNormalizedS p r) := by
  let : NeZero (ribbonTwistLevel r) := ⟨(ribbonTwistLevel_pos r).ne'⟩
  obtain ⟨s,t⟩ := (exists_center_modular_representation p hs r ht).choose_spec
  exact CongruenceMatrices.ofKernel (centerModularRepresentation p hs r ht) s t kernel

end CatLib.FusionCenter
