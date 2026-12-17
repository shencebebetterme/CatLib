/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:05:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftedRows
public import CatLib.FusionCategory.Frobenius.DiagonalWords

/-! # Source data for the diagonal pairs

The lifts are simultaneous over the center. The choice of objects
realizing target words can be compared to these pairs afterwards.
-/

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

structure PairSource (δ : ℂ) where
  D : Type 1
  [cat : Category.{0} D]
  [fusion : FusionCategory ℂ D]
  F : D ⥤ E
  [add : F.Additive]
  [linear : F.Linear ℂ]
  [monoidal : F.Monoidal]
  q : PivotalStructure D
  n : SourceNorm q w
  defect : n.K = (w (δ ^ 2))⁻¹
  src : Center C → D
  iso : ∀ A, F.obj (src A) ≅ T.tensor.obj.obj ((A.1ᘁ : C), mop A.1)
  rows : ∃ a : ∀ A : Center C, BlockFrame SimpleClass.rep A, ∀ A j,
    ∃ g : src A ⟶ src ((a A).label j).rep, n.r g ≤ 1 ∧ F.map g = (iso A).hom ≫
      (δ • T.tensor.obj.map (rightAdjointMate ((a A).ι j).f ×ₘ ((a A).π j).f.mop)) ≫
      (iso ((a A).label j).rep).inv

attribute [instance] PairSource.cat PairSource.fusion PairSource.add PairSource.linear PairSource.monoidal

namespace CentralLift
open FusionTree FusionTree.Exterior
variable {D R : Type 1} [Category.{0} D] [Category.{0} R]
    [FusionCategory ℂ D] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (e : D ≌ Center C) [e.functor.Linear ℂ] [e.functor.Monoidal]
    [S.tensor.obj.Monoidal] [T.tensor.obj.Monoidal] [Fintype (SimpleClass R)]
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

def source : PairSource T w δ := by
  let Q := presentations S L hc
  letI := e.inverseMonoidal
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let : e.inverse.Linear ℂ := Equivalence.inverseLinear (R := ℂ) e
  let y := fun A => SumFrame.dualImage e.inverse t A (x A)
  exact {
    D := Q.Obj
    F := forget S T e Q
    q := Q.pivot (delignePivotal ℂ S p)
    n := sourceNorm S hc hp hw hz hd h
    defect := rfl
    src := src S e Q x y
    iso := iso S T e Q x y
    rows := rows S T e hc hp hw hz hd h x t hm q he }

end CentralLift
end CatLib.Frobenius
