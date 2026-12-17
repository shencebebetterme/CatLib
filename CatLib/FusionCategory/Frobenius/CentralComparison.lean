/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:52:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChangeTensor
public import CatLib.FusionCategory.Frobenius.ExteriorTensor
public import CatLib.FusionCategory.Frobenius.PullDualJoin
public import CatLib.FusionCategory.Frobenius.MarkedRows

/-! # Product and unit comparisons for the forgetful functor in both factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)
open Functor.LaxMonoidal Functor.Monoidal
variable [e.functor.Monoidal] [e.inverse.Monoidal] [e.counit.IsMonoidal]
    [T.tensor.obj.Monoidal] {A B Z U : Center C}
    (x : SumFrame L (e.inverse.obj A)) (y : SumFrame L (e.inverse.obj B))
    (z : SumFrame L (e.inverse.obj Z)) (u : SumFrame L (e.inverse.obj U))

omit [e.functor.Linear ℂ] in
theorem back_tensor (A B : Center C) :
    μ (base e) (e.inverse.obj A) (e.inverse.obj B) ≫
      (base e).map (μ e.inverse A B) ≫ (back e (A ⊗ B)).hom =
        (back e A).hom ⊗ₘ (back e B).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.counit) A B
  simp only [comp_μ,Category.assoc,id_μ,Category.comp_id] at h
  unfold base
  erw [comp_μ,Center.forget_μ,Category.id_comp]
  exact congrArg (fun g => g.f) h

omit [e.functor.Linear ℂ] in
theorem back_unit :
    ε (base e) ≫ (base e).map (ε e.inverse) ≫ (back e (𝟙_ (Center C))).hom = 𝟙 _ := by
  have h := NatTrans.IsMonoidal.unit (τ := e.counit)
  simp only [comp_ε,Category.assoc,id_ε] at h
  unfold base
  erw [comp_ε,Center.forget_ε,Category.id_comp]
  exact congrArg (fun g => g.f) h

local notation "G" => ExteriorFunctor.functor S T (base e)

def tensorMap (A B Z U : Center C) :=
  μ S.tensor.obj (e.inverse.obj A,mop (e.inverse.obj B)) (e.inverse.obj Z,mop (e.inverse.obj U)) ≫
    exteriorMap S (μ e.inverse A Z) (μ e.inverse U B)

theorem tensorMap_image :
    μ (G) (S.tensor.obj.obj (e.inverse.obj A,mop (e.inverse.obj B)))
      (S.tensor.obj.obj (e.inverse.obj Z,mop (e.inverse.obj U))) ≫
      (G).map (tensorMap S e A B Z U) ≫
        (image S T e P (SumFrame.product e.inverse x z) (SumFrame.product e.inverse u y)).hom =
      ((image S T e P x y).hom ⊗ₘ (image S T e P z u).hom) ≫
        μ T.tensor.obj (A.1,mop B.1) (Z.1,mop U.1) := by
  apply ExteriorFunctor.change_tensor S.tensor.obj T.tensor.obj
    ((base e).prod (reversedFunctor (base e))) (G) (ExteriorFunctor.compare S T (base e))
    (X := (e.inverse.obj A,mop (e.inverse.obj B))) (Y := (e.inverse.obj Z,mop (e.inverse.obj U)))
    (Z := (e.inverse.obj (A ⊗ Z),mop (e.inverse.obj (U ⊗ B))))
    (A := (A.1,mop B.1)) (B := (Z.1,mop U.1))
    (μ e.inverse A Z ×ₘ (μ e.inverse U B).mop)
    ((back e A).hom ×ₘ (back e B).hom.mop) ((back e Z).hom ×ₘ (back e U).hom.mop)
    ((back e (A ⊗ Z)).hom ×ₘ (back e (U ⊗ B)).hom.mop)
  exact Prod.ext (back_tensor e A Z) (congrArg Quiver.Hom.mop (back_tensor e U B))


def neutralMap :=
  ε S.tensor.obj ≫ exteriorMap S (ε e.inverse) (ε e.inverse)

theorem neutralMap_image (v : SumFrame L (e.inverse.obj (𝟙_ (Center C)))) :
    ε (G) ≫ (G).map (neutralMap S e) ≫ (image S T e P v v).hom = ε T.tensor.obj := by
  apply ExteriorFunctor.change_unit S.tensor.obj T.tensor.obj
    ((base e).prod (reversedFunctor (base e))) (G) (ExteriorFunctor.compare S T (base e))
    (X := (e.inverse.obj (𝟙_ (Center C)),mop (e.inverse.obj (𝟙_ (Center C)))))
    (ε e.inverse ×ₘ (ε e.inverse).mop)
    ((back e (𝟙_ (Center C))).hom ×ₘ (back e (𝟙_ (Center C))).hom.mop)
  exact Prod.ext (back_unit e) (congrArg Quiver.Hom.mop (back_unit e))

end CatLib.Frobenius.CentralLift
