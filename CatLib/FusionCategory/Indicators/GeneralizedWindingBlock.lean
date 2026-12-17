/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:36:51 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedIndicator
public import CatLib.FusionCategory.Indicators.CentralRotationAdjunction

/-! # Cutting a generalized winding at an entire block

In degree `m+1`, winding `l+1` moves the first `l+1` letters past the
central input in a single crossing. Vectorizing that input gives an
ordinary pivotal rotation after crossing its color with the moving block.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.FusionCenter
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The single rotation of the moving block against the remaining block. -/
def centralBlockRotationLinear (Z : Center C) (p : PivotalStructure C) (V : C)
    (a b n : ℕ) (h : a+b=n) : Module.End k (Z.1 ⟶ tensorPowerObject V n) where
  toFun := (centralWordRotation Z p).block V a b n h
  map_add' f g := by
    simp [TensorWordRotation.block, centralWordRotation, centralRotate, centralRotateWith,
      monoidalComp, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' t f := by
    simp [TensorWordRotation.block, centralWordRotation, centralRotate, centralRotateWith,
      monoidalComp, Linear.smul_comp, Linear.comp_smul]

/-- A positive winding through at most one turn is the rotation of a single block. -/
theorem generalizedRotationLinear_pow_eq_block (Z : Center C) (p : PivotalStructure C)
    (V : C) (m l : ℕ) (hl : l ≤ m) :
    generalizedRotationLinear k Z p V m ^ (l+1) =
      centralBlockRotationLinear k Z p V (l+1) (m-l) (m+1) (by omega) := by
  ext f
  rw [Module.End.pow_apply]
  exact (centralWordRotation Z p).iterate_eq_block V m l hl f

attribute [local instance] centerRigid in
/-- On invariant tensors the central block rotation crosses its external color
with all the moving strands together and then applies ordinary pivotal rotation. -/
theorem externalVector_windingBlock (W : Center C) (p : PivotalStructure C) (V : C)
    (m l : ℕ) (hl : l ≤ m) (f : (W.1ᘁ : C) ⟶ tensorPowerObject V (m+1)) :
    let X := tensorPowerObject V (l+1)
    let Y := tensorPowerObject V (m-l)
    let cut := powerCut V (l+1) (m-l) (m+1) (by omega)
    let close := powerCut V (m-l) (l+1) (m+1) (by omega)
    let a : 𝟙_ C ⟶ X ⊗ (W.1 ⊗ Y) :=
      externalVector W (f ≫ cut.inv) ⊗≫ (W.2.β X).hom ▷ Y ⊗≫ 𝟙 _
    externalVector W ((generalizedRotationLinear k (Wᘁ : Center C) p V m ^ (l+1)) f) =
      rotateForm p X (W.1 ⊗ Y) a ≫ (α_ W.1 Y X).hom ≫ W.1 ◁ close.hom := by
  intro X Y cut close a
  rw [generalizedRotationLinear_pow_eq_block k _ p V m l hl]
  change externalVector W (centralRotate (Wᘁ : Center C) p X Y (f ≫ cut.inv) ≫ close.hom) = _
  rw [externalVector_postcomp, centralRotate, externalVector_centralRotateWith, Category.assoc]
  rfl

section Fusion
variable {A : Type*} [Category* A] [Abelian A] [Linear ℂ A] [MonoidalCategory A]
    [RigidCategory A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]
    [RigidCategory (Center A)] [IsFusionCategory ℂ (Center A)]

omit [IsFusionCategory ℂ (Center A)] in
/-- The trace definition of the indicator in winding `l+1` can be evaluated
by a single crossing at the two specified cuts, including unequal blocks. -/
theorem generalizedIndicator_eq_trace_block (p : PivotalStructure A) (r : RibbonStructure (Center A))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (i : SimpleClass (Center A)) (V : A)
    (m l : ℕ) (hl : l ≤ m) :
    generalizedIndicator p r ht i V m ((l+1 : ℕ) : ℤ) =
      LinearMap.trace ℂ _ (centralBlockRotationLinear ℂ i.rep p V (l+1) (m-l) (m+1) (by omega)) := by
  simp only [generalizedIndicator, zpow_natCast, Units.val_pow_eq_pow_val,
    generalizedRotationUnit_val, generalizedRotationLinear_pow_eq_block ℂ _ p V m l hl]

end Fusion
end CatLib
