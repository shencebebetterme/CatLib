/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:05:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairSource
public import CatLib.FusionCategory.DeligneProduct

/-! # Using the matrix model for the two copies of the center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory ℂ C] [FusionCategory ℂ E]
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E) (w : AbsoluteValue ℂ ℝ≥0)
local notation "J" => T.tensor.obj

namespace CentralLift
open DeligneTensorProduct
attribute [local instance] fusionProductCategory
open FusionTree FusionTree.Exterior
variable {D : Type 1} [Category.{0} D]
    [FusionCategory ℂ D]
    (e : D ≌ Center C) [e.functor.Linear ℂ] [e.functor.Monoidal]
    [T.tensor.obj.Monoidal]
    {I H : Type} {L : I → D} [∀ i, Simple (L i)]
    (hc : Function.Surjective (fun i => SimpleClass.of (L i)))
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)
    (x : ∀ A, SumFrame L (e.inverse.obj A)) (t : ∀ i, Partner L i)
    (hm : SumFrame.Mates t l w)
    (q : PivotalStructure C)
    (he : ∀ (X : Center C) [Simple X], pivotalDimension ℂ p (e.inverse.obj X) =
      pivotalDimension ℂ (centerPivotal q) X)


def matrixSource : PairSource T w δ := by
  let := SimpleClass.fintype ℂ (FusionProduct ℂ D Dᴹᵒᵖ)
  exact source T (ofFusion ℂ D Dᴹᵒᵖ) e hc hp hw hz hd h x t hm q he

end CentralLift
end CatLib.Frobenius
