/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:19:25 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignSector
public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Center.InducedUnit

/-! # Character twists after tensoring by a central object of dimension minus one -/
@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category* A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
    [RigidCategory A] [MonoidalPreadditive A] [IsFusionCategory ℂ A] [Fintype (SimpleClass A)]
    [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]

/-- The twist of the translate of an induced-unit simple is the transfer
eigenvalue at a central involution of pivotal dimension and twist minus one. -/
theorem twist_translate_of_negative_involution (p : PivotalStructure A) (hs : p.IsSpherical)
    (S : Center A) (sq : S ⊗ S ≅ 𝟙_ (Center A)) (dimS : pivotalDimension ℂ p S.1 = -1)
    (θS : (centerBraidingTwist p).θ.hom.app S = (-1 : ℂ) • 𝟙 S)
    (b : SimpleClass (Center A)) (hb : b ∈ inducedUnitSupport (C := A))
    {f : b.rep.1 ⟶ 𝟙_ A} (hf : f ≠ 0) {x : ℂ} (hx : transfer p S.1 b.rep f = x • f) :
    let r := ribbonCenterOfSpherical ℂ p hs
    twistScalar ℂ r (tensorSimplePerm S sq b) = x := by
  intro r
  let Z := b.rep
  let q := tensorSimplePerm S sq
  let : (tensorLeft S).IsEquivalence :=
    (tensorLeftEquivalenceOfInverse sq sq).isEquivalence_functor
  let : Simple (S ⊗ Z) := simple_obj (tensorLeft S) Z
  let : Simple (Z ⊗ S) := Simple.of_iso (β_ Z S)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (doubleBraiding Z S).hom
  have crossed : (Z.2.β S.1).hom ≫ (S.2.β Z.1).hom = c • 𝟙 (Z.1 ⊗ S.1) :=
    congrArg Center.Hom.f hc.symm
  have loop := congrArg Center.Hom.f (monodromyLoop_eq_eigenvalue p Z S hf hx)
  rw [monodromyLoop_underlying, crossed, pivotalPartialRight_scalar] at loop
  change (c * pivotalDimension ℂ p S.1) • 𝟙 Z.1 = x • 𝟙 Z.1 at loop
  rw [dimS, mul_neg_one] at loop
  have coeff : -c = x := smul_left_injective ℂ hf (by
    simpa only [Linear.smul_comp, Category.id_comp] using congrArg (fun a => a ≫ f) loop)
  have ztwist : r.θ.hom.app Z = 𝟙 Z := by
    rw [← twistScalar_smul_id ℂ r b, inducedUnitSupport_twist p r (centerBraidingTwist_induced p) b hb,
      one_smul]
  have stwist : r.θ.hom.app S = (-1 : ℂ) • 𝟙 S := θS
  have twist : r.θ.hom.app (Z ⊗ S) = x • 𝟙 (Z ⊗ S) := by
    rw [r.tensor, ztwist, stwist, MonoidalCategory.tensorHom_def]
    change (doubleBraiding Z S).hom ≫ (𝟙 Z ▷ S) ≫ Z ◁ ((-1 : ℂ) • 𝟙 S) = _
    rw [← hc, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, id_whiskerRight,
      Category.id_comp, Linear.comp_smul, Category.comp_id, smul_smul, neg_one_mul, coeff]
  let e := tensorSimplePermRep S sq b ≪≫ β_ S Z
  have nat := r.θ.hom.naturality e.hom
  change e.hom ≫ r.θ.hom.app (Z ⊗ S) = r.θ.hom.app (q b).rep ≫ e.hom at nat
  rw [twist, ← twistScalar_smul_id ℂ r (q b)] at nat
  change e.hom ≫ (x • 𝟙 (Z ⊗ S)) = (twistScalar ℂ r (q b) • 𝟙 (q b).rep) ≫ e.hom at nat
  simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] at nat
  have ne : e.hom ≠ 0 := fun h => id_nonzero (q b).rep (by simpa [h] using e.hom_inv_id.symm)
  exact smul_left_injective ℂ ne nat.symm

end CatLib.InducedUnit
