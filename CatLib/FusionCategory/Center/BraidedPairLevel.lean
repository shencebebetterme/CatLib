/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:44:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidedPairBasis
public import CatLib.FusionCategory.Center.BraidedPairTwist

/-! # The twist level of the center of a modular category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category* A] [Abelian A] [Linear ℂ A] [MonoidalCategory A] [BraidedCategory A]
  [RigidCategory A] [MonoidalPreadditive A] [IsFusionCategory ℂ A] [Fintype (SimpleClass A)]
  [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]
  (r : RibbonStructure A) (p : PivotalStructure A)
  (compat : ∀ X, r.θ.hom.app X ≫ (drinfeldIso X).hom = p.iso.hom.app X)
  (separate : Function.Injective (hopfLinkCharacter r)) (u : RibbonStructure (Center A))
  (hu : CenterTwistInducedBy p u.toBraidingTwist)

include compat hu separate
omit [Fintype (SimpleClass (Center A))] in
/-- On the paired simple labels the twist is the ratio of the ordinary twists. -/
theorem braidedPairLabel_twist (i j : SimpleClass A) :
    twistScalar ℂ u (braidedPairLabel r separate (i,j)) = twistScalar ℂ r i * (twistScalar ℂ r j)⁻¹ := by
  let b := braidedPairLabel r separate (i,j)
  let e := braidedPairLabelRepIso r separate i j
  have nz : e.hom ≠ 0 := by
    intro z
    exact id_nonzero b.rep (by simpa [z] using e.hom_inv_id.symm)
  have nat := u.θ.hom.naturality e.hom
  change e.hom ≫ u.θ.hom.app (braidedPairLift i.rep j.rep) = u.θ.hom.app b.rep ≫ e.hom at nat
  rw [braidedPairLift_twist p r compat u hu i j,←twistScalar_smul_id ℂ u b,
    Linear.comp_smul,Linear.smul_comp] at nat
  apply smul_left_injective ℂ nz
  exact (congrArg (twistScalar ℂ u b • ·) (Category.id_comp e.hom).symm).trans
    (nat.symm.trans (congrArg ((twistScalar ℂ r i * (twistScalar ℂ r j)⁻¹) • ·) (Category.comp_id e.hom)))

/-- The canonical center of a modular category has exactly its original twist level. -/
theorem braidedPairTwistLevel (hs : p.IsSpherical) : ribbonTwistLevel u = ribbonTwistLevel r := by
  have small := (ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _)
  have big := (ribbonTwistLevel_dvd_iff u _).mp (dvd_refl _)
  apply Nat.dvd_antisymm
  · apply (ribbonTwistLevel_dvd_iff u _).mpr
    intro b
    obtain ⟨⟨i,j⟩,rfl⟩ := (braidedPairEquiv r p hs separate u hu).surjective b
    rw [braidedPairEquiv_apply,braidedPairLabel_twist r p compat separate u hu,mul_pow,inv_pow,small,small,inv_one,mul_one]
  · apply (ribbonTwistLevel_dvd_iff r _).mpr
    intro i
    let v := fusionUnitClass (C:=A) ℂ
    have unit : twistScalar ℂ r v = 1 := twistScalar_eq_one_of_occurs ℂ r (𝟙_ A)
      (twist_tensorUnit r.toBraidingTwist) v (by
        rw [(Linear.homCongr ℂ (Iso.refl v.rep) (fusionUnitClassRepIso (C:=A) ℂ).symm).finrank_eq,
          finrank_endomorphism_simple_eq_one]; decide)
    have eq := big (braidedPairLabel r separate (i,v))
    rwa [braidedPairLabel_twist r p compat separate u hu,unit,inv_one,mul_one] at eq

end CatLib.FusionCenter
