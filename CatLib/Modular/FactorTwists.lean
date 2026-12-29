/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:58:46 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.Modular.PositiveTwist

/-! # Twist scalars on fusion factors

The restriction and product identities from `Transitive.Factors` and
`MugerMoments` (Ce Shen, 2026) only need the scalar twist identities on
simple objects. Their previous names are retained for downstream use.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] (r : RibbonStructure C)

/-- Centralizing factors have multiplicative twist on each simple product. -/
theorem ClosedSimpleClasses.central_pair_twist (i j l : SimpleClass C)
    (c : Centralizes i.rep j.rep) (e : l.rep ≅ i.rep ⊗ j.rep) :
    twistScalar k r l = twistScalar k r i * twistScalar k r j :=
  twistScalar_of_iso r l e (scalarTwist_tensor r c
    (twistScalar_smul_id k r i).symm (twistScalar_smul_id k r j).symm)

/-- A supported simple has the same twist in the factor and the ambient category. -/
theorem Transitive.factor_twist [Fintype (SimpleClass C)] (A : ClosedSimpleClasses k C)
    (i : SimpleClass A.Category) :
    twistScalar k r (A.simpleEquiv i).1 = twistScalar k (A.restrictRibbon r) i := by
  apply twistScalar_of_iso r _ (A.underlyingRepIso i)
  let F := A.property.ι
  have e : F.map ((A.restrictRibbon r).θ.hom.app i.rep) = r.θ.hom.app (F.obj i.rep) := rfl
  exact e.symm.trans (by
    rw [← twistScalar_smul_id k (A.restrictRibbon r), F.map_smul]
    rfl)

end CatLib
