/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:07:01 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignSector
public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.FusionCategory.Center.NegativeInvolutionTwist
public import CatLib.FusionCategory.Center.InducedUnit

/-! # The ribbon twist on the central sign of the spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)

/-- The negative and positive lifts of the unit have the same underlying
Drinfeld map, while their pivotal components differ by the sign. -/
theorem centralSign_twist :
    (centerBraidingTwist (coverPivotal sd)).θ.hom.app (centralSign sd) =
      (-1 : ℂ) • 𝟙 (centralSign sd) := by
  let p := coverPivotal sd
  let S := centralSign sd
  let U : Center (Cover sd) := 𝟙_ _
  have same : (centerDrinfeld S).1 = (centerDrinfeld U).1 := by rfl
  have unit := centerBraidingTwist_induced p U
  rw [show (centerBraidingTwist p).θ.hom.app U = 𝟙 U from twist_tensorUnit _, Center.id_f] at unit
  change 𝟙 U.1 ≫ centerDrinfeld U = p.iso.hom.app U.1 at unit
  rw [Category.id_comp] at unit
  have comp := congrArg Subtype.val (centerBraidingTwist_induced p S)
  have dr : (centerDrinfeld S).1 = (p.iso.hom.app U.1).1 :=
    same.trans (congrArg Subtype.val unit)
  let u := (SphericalCover.forget _).mapIso (p.iso.app U.1)
  let : IsIso (p.iso.hom.app U.1).1 := inferInstanceAs (IsIso u.hom)
  apply Center.ext
  apply Subtype.ext
  apply (cancel_mono (p.iso.hom.app U.1).1).mp
  change ((centerBraidingTwist p).θ.hom.app S).f.1 ≫ (p.iso.hom.app U.1).1 =
    ((-1 : ℂ) • 𝟙 (𝟙_ C)) ≫ (p.iso.hom.app U.1).1
  rw [Linear.smul_comp, Category.id_comp, ← dr]
  exact comp.trans (by rw [dr]; rfl)

variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]

/-- On an induced-unit constituent, the unsquared twist after translation by
the sign equals the transfer character evaluated at that sign. -/
theorem centralSignPerm_twist_of_transfer (b : SimpleClass (Center (Cover sd)))
    (hb : b ∈ inducedUnitSupport (C := Cover sd))
    {f : b.rep.1 ⟶ 𝟙_ (Cover sd)} (hf : f ≠ 0) {x : ℂ}
    (hx : transfer (coverPivotal sd) (signObject sd) b.rep f = x • f) :
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    twistScalar ℂ r (tensorSimplePerm (centralSign sd) (centralSign_square sd) b) = x :=
  InducedUnit.twist_translate_of_negative_involution (coverPivotal sd) (coverPivotal_spherical sd)
    (centralSign sd) (centralSign_square sd) (signObject_dimension sd) (centralSign_twist sd) b hb hf hx

end CatLib.SelfDualSphericalization
