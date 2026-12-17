/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:26:18 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedRotation
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Indicators.HigherRotationPeriod

/-! # Full rotation of a central-source indicator

After every output strand has passed around the central input, the sole
remaining operation on the input is its inverse ribbon twist. This is
the positive-degree case of Ng–Schauenburg, Lemma 2.7.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib.FusionCenter
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The coherent tensor-word rotation with the specified central input. -/
def centralWordRotation (Z : Center C) (p : PivotalStructure C) : TensorWordRotation Z.1 where
  rotate := centralRotate Z p
  natural_first := centralRotate_natural_first Z p
  natural_rest := centralRotate_natural_rest Z p
  tensor := centralRotate_tensor Z p

/-- The operator on a word of positive length rotates its first factor. -/
def generalizedRotation (Z : Center C) (p : PivotalStructure C) (V : C) (m : ℕ) :
    (Z.1 ⟶ tensorPowerObject V (m+1)) → (Z.1 ⟶ tensorPowerObject V (m+1)) :=
  (centralWordRotation Z p).block V 1 m (m+1) (by omega)

/-- Each strand crosses the cut exactly once in a full rotation. -/
theorem generalizedRotation_iterate (Z : Center C) (p : PivotalStructure C)
    (t : BraidingTwist (Center C)) (ht : CenterTwistInducedBy p t) (V : C) (m : ℕ)
    (f : Z.1 ⟶ tensorPowerObject V (m+1)) :
    (generalizedRotation Z p V m)^[m+1] f = (t.θ.inv.app Z).f ≫ f := by
  change (((centralWordRotation Z p).block V 1 m (m+1) _)^[m+1]) f = _
  rw [TensorWordRotation.iterate_block]
  let n := m+1
  have h : powerCut V n 0 n (by omega) = ρ_ (tensorPowerObject V n) :=
    Iso.ext (tensorPowerConcat_unit V n)
  change centralRotate Z p (tensorPowerObject V n) (𝟙_ C) (f ≫ (powerCut V n 0 n _).inv) ≫
    (powerCut V 0 n n _).hom = _
  rw [h,centralRotate_to_unit Z p t ht]
  change ((t.θ.inv.app Z).f ≫ f ≫ (λ_ _).inv) ≫ ((λ_ _).hom ≫ 𝟙 _) = _
  simp

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The generalized rotation as a linear endomorphism on the multiplicity space. -/
def generalizedRotationLinear (Z : Center C) (p : PivotalStructure C) (V : C) (m : ℕ) :
    Module.End k (Z.1 ⟶ tensorPowerObject V (m+1)) where
  toFun := generalizedRotation Z p V m
  map_add' f g := by
    simp [generalizedRotation,TensorWordRotation.block,centralWordRotation,centralRotate,centralRotateWith,
      monoidalComp,Preadditive.add_comp,Preadditive.comp_add]
  map_smul' a f := by
    simp [generalizedRotation,TensorWordRotation.block,centralWordRotation,centralRotate,centralRotateWith,
      monoidalComp,Linear.smul_comp,Linear.comp_smul]

/-- The full power of the generalized indicator operator precomposes with
the inverse twist. -/
theorem generalizedRotationLinear_pow_apply (Z : Center C) (p : PivotalStructure C)
    (t : BraidingTwist (Center C)) (ht : CenterTwistInducedBy p t) (V : C) (m : ℕ)
    (f : Z.1 ⟶ tensorPowerObject V (m+1)) :
    (generalizedRotationLinear k Z p V m ^ (m+1)) f = (t.θ.inv.app Z).f ≫ f := by
  rw [Module.End.pow_apply]
  exact generalizedRotation_iterate Z p t ht V m f

/-- A scalar inverse twist on the central source gives that same scalar
on every tensor multiplicity space after a full rotation. -/
theorem generalizedRotationLinear_pow_of_scalar (Z : Center C) (p : PivotalStructure C)
    (t : BraidingTwist (Center C)) (ht : CenterTwistInducedBy p t) (V : C) (m : ℕ)
    (u : k) (scalar : (t.θ.inv.app Z).f = u • 𝟙 Z.1) :
    generalizedRotationLinear k Z p V m ^ (m+1) = u • 1 := by
  ext f
  rw [generalizedRotationLinear_pow_apply k Z p t ht,scalar]
  change (u • 𝟙 Z.1) ≫ f = u • f
  simp only [Linear.smul_comp,Category.id_comp]

section Simple

variable {A : Type*} [Category* A] [Abelian A] [Linear ℂ A]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]
    [RigidCategory (Center A)] [IsFusionCategory ℂ (Center A)]

/-- The twist acts by a nonzero scalar on a central simple. -/
theorem centerTwistScalar_ne_zero (r : RibbonStructure (Center A)) (i : SimpleClass (Center A)) :
    twistScalar ℂ r i ≠ 0 := by
  intro zero
  have h := twistScalar_smul_id ℂ r i
  rw [zero,zero_smul] at h
  have cancel : r.θ.inv.app i.rep ≫ r.θ.hom.app i.rep = 𝟙 i.rep := r.θ.inv_hom_id_app i.rep
  rw [←h,comp_zero] at cancel
  exact id_nonzero i.rep cancel.symm

/-- For a central simple the full rotation is the reciprocal of its
ribbon twist times the identity on the multiplicity space. -/
theorem generalizedRotationLinear_pow_simple (p : PivotalStructure A)
    (r : RibbonStructure (Center A)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (i : SimpleClass (Center A)) (V : A) (m : ℕ) :
    generalizedRotationLinear ℂ i.rep p V m ^ (m+1) = (twistScalar ℂ r i)⁻¹ • 1 := by
  apply generalizedRotationLinear_pow_of_scalar ℂ i.rep p r.toBraidingTwist ht
  let z := twistScalar ℂ r i
  have nz : z ≠ 0 := centerTwistScalar_ne_zero r i
  have h : r.θ.inv.app i.rep = z⁻¹ • 𝟙 i.rep := by
    apply (cancel_mono (r.θ.hom.app i.rep)).mp
    rw [Iso.inv_hom_id_app,←twistScalar_smul_id ℂ r i,Linear.smul_comp]
    change 𝟙 i.rep = z⁻¹ • (𝟙 i.rep ≫ (z • 𝟙 i.rep))
    simp [smul_smul,nz]
  exact congrArg Center.Hom.f h

end Simple
end CatLib
