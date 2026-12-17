/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:22:10 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedIndicator

/-! # Transport of generalized rotations along an isomorphism of the tensor factor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter

variable {C : Type*} [Category* C] [MonoidalCategory C] {V W : C}

/-- Apply the same isomorphism on every strand of a right-associated tensor power. -/
def tensorPowerCongr (e : V ≅ W) : (n : ℕ) → tensorPowerObject V n ≅ tensorPowerObject W n
  | 0 => Iso.refl _
  | n+1 => e ⊗ᵢ tensorPowerCongr e n

private theorem powerCut_natural (e : V ≅ W) (a b n : ℕ) (h : b+a=n) :
    ((tensorPowerCongr e a).hom ⊗ₘ (tensorPowerCongr e b).hom) ≫ (powerCut W a b n h).hom =
      (powerCut V a b n h).hom ≫ (tensorPowerCongr e n).hom := by
  subst n
  simp only [powerCut,eqToIso_refl,Iso.trans_refl]
  induction a with
  | zero => simp [tensorPowerCongr,tensorPowerConcat,tensorPowerObject]
  | succ a ih =>
    change ((e.hom ⊗ₘ _) ⊗ₘ _) ≫ (α_ _ _ _).hom ≫ (W ◁ (tensorPowerConcat W a b).hom) =
      ((α_ _ _ _).hom ≫ (V ◁ (tensorPowerConcat V a b).hom)) ≫ (e.hom ⊗ₘ (tensorPowerCongr e (b+a)).hom)
    rw [associator_naturality_assoc,Category.assoc,tensorHom_comp_whiskerLeft,whiskerLeft_comp_tensorHom,ih]

/-- Tensor-word rotation commutes with changing all the output strands by
the same isomorphism. -/
theorem TensorWordRotation.block_natural {L : C} (R : TensorWordRotation L) (e : V ≅ W)
    (a b n : ℕ) (h : a+b=n) (f : L ⟶ tensorPowerObject V n) :
    R.block W a b n h (f ≫ (tensorPowerCongr e n).hom) =
      R.block V a b n h f ≫ (tensorPowerCongr e n).hom := by
  let u := (tensorPowerCongr e a).hom
  let v := (tensorPowerCongr e b).hom
  have hi : (tensorPowerCongr e n).hom ≫ (powerCut W a b n (by omega)).inv =
      (powerCut V a b n (by omega)).inv ≫ (u ⊗ₘ v) := by
    apply (cancel_mono (powerCut W a b n (by omega)).hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,powerCut_natural,
      Iso.inv_hom_id_assoc,u,v]
  have rot (g : L ⟶ tensorPowerObject V a ⊗ tensorPowerObject V b) :
      R.rotate _ _ (g ≫ (u ⊗ₘ v)) = R.rotate _ _ g ≫ (v ⊗ₘ u) := by
    rw [tensorHom_def,←Category.assoc,R.natural_rest,R.natural_first,Category.assoc,←tensorHom_def']
  simp only [TensorWordRotation.block]
  rw [Category.assoc,hi,←Category.assoc,rot,Category.assoc,powerCut_natural,Category.assoc]

section
variable [RigidCategory C] [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [RigidCategory (Center C)] (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (i : SimpleClass (Center C))
set_option backward.isDefEq.respectTransparency false

/-- Changing the physical object by an isomorphism preserves the winding-one indicator. -/
theorem generalizedIndicator_one_of_iso (e : V ≅ W) (m : ℕ) :
    generalizedIndicator p r ht i W m 1 = generalizedIndicator p r ht i V m 1 := by
  let E := Linear.homCongr ℂ (Iso.refl i.rep.1) (tensorPowerCongr e (m+1))
  let A := generalizedRotationLinear ℂ i.rep p V m
  let B := generalizedRotationLinear ℂ i.rep p W m
  have intertwine (f : i.rep.1 ⟶ tensorPowerObject V (m+1)) : B (E f) = E (A f) := by
    change generalizedRotation i.rep p W m ((𝟙 _ ≫ f) ≫ _) = (𝟙 _ ≫ _) ≫ _
    simp only [Category.id_comp]
    exact (centralWordRotation i.rep p).block_natural e 1 m (m+1) (by omega) f
  have eq : E.conj A = B := by
    ext f
    obtain ⟨g,rfl⟩ := E.surjective f
    simpa [LinearEquiv.conj_apply] using (intertwine g).symm
  simp only [generalizedIndicator,zpow_one,generalizedRotationUnit_val]
  exact (congrArg (LinearMap.trace ℂ _) eq.symm).trans (LinearMap.trace_conj' A E)
end

end CatLib
