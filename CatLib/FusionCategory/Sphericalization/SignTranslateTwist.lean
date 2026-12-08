module

public import CatLib.FusionCategory.Sphericalization.SignSector
public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.FusionCategory.Center.TransferMonodromy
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
    twistScalar ℂ r (tensorSimplePerm (centralSign sd) (centralSign_square sd) b) = x := by
  intro r
  let S := centralSign sd
  let Z := b.rep
  let p := coverPivotal sd
  let q := tensorSimplePerm S (centralSign_square sd)
  let : (tensorLeft S).IsEquivalence :=
    (tensorLeftEquivalenceOfInverse (centralSign_square sd) (centralSign_square sd)).isEquivalence_functor
  let : Simple (S ⊗ Z) := simple_obj (tensorLeft S) Z
  let : Simple (Z ⊗ S) := Simple.of_iso (β_ Z S)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (doubleBraiding Z S).hom
  have crossed : (Z.2.β S.1).hom ≫ (S.2.β Z.1).hom = c • 𝟙 (Z.1 ⊗ S.1) :=
    congrArg Center.Hom.f hc.symm
  have loop := congrArg Center.Hom.f (monodromyLoop_eq_eigenvalue p Z S hf hx)
  rw [monodromyLoop_underlying, crossed, pivotalPartialRight_scalar] at loop
  change (c * pivotalDimension ℂ p (signObject sd)) • 𝟙 Z.1 = x • 𝟙 Z.1 at loop
  rw [signObject_dimension, mul_neg_one] at loop
  have coeff : -c = x := smul_left_injective ℂ hf (by
    simpa only [Linear.smul_comp, Category.id_comp] using congrArg (fun a => a ≫ f) loop)
  have ztwist : r.θ.hom.app Z = 𝟙 Z := by
    rw [← twistScalar_smul_id ℂ r b, inducedUnitSupport_twist p r (centerBraidingTwist_induced p) b hb,
      one_smul]
  have stwist : r.θ.hom.app S = (-1 : ℂ) • 𝟙 S := centralSign_twist sd
  have twist : r.θ.hom.app (Z ⊗ S) = x • 𝟙 (Z ⊗ S) := by
    rw [r.tensor, ztwist, stwist, MonoidalCategory.tensorHom_def]
    change (doubleBraiding Z S).hom ≫ (𝟙 Z ▷ S) ≫ Z ◁ ((-1 : ℂ) • 𝟙 S) = _
    rw [← hc, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Linear.comp_smul, Category.comp_id, smul_smul, neg_one_mul, coeff]
  let e := tensorSimplePermRep S (centralSign_square sd) b ≪≫ β_ S Z
  have nat := r.θ.hom.naturality e.hom
  change e.hom ≫ r.θ.hom.app (Z ⊗ S) = r.θ.hom.app (q b).rep ≫ e.hom at nat
  rw [twist, ← twistScalar_smul_id ℂ r (q b)] at nat
  change e.hom ≫ (x • 𝟙 (Z ⊗ S)) = (twistScalar ℂ r (q b) • 𝟙 (q b).rep) ≫ e.hom at nat
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at nat
  have ne : e.hom ≠ 0 := fun h => id_nonzero (q b).rep (by simpa [h] using e.hom_inv_id.symm)
  exact smul_left_injective ℂ ne nat.symm

end CatLib.SelfDualSphericalization
