/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:13:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureTransfer
public import CatLib.FusionCategory.Frobenius.MatrixCrossing
public import CatLib.FusionCategory.Frobenius.MarkCentral
public import CatLib.FusionCategory.Frobenius.SumCrossings

/-! # Integral half-braidings on the target via the two copies of the center -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)
open DeligneTensorProduct Functor.LaxMonoidal
attribute [local instance] fusionProductCategory
variable [BraidedCategory D] [e.functor.Braided]
    (i j : FusionTree I × FusionTree I)
local notation "T" => ofFusion ℂ C Cᴹᵒᵖ
local notation "Fc" => CategoryTheory.Functor.prod (base e) (reversedFunctor (base e))
local notation "nn" => CentralLift.norm S P hp hw hz hd h

abbrev crossIn (L : I → D) (i j : FusionTree I × FusionTree I) :
    pairAt L i ⊗ pairAt L j ≅ pairAt L j ⊗ pairAt L i :=
  (β_ (i.1.obj L) (j.1.obj L)).prod (β_ (i.2.obj L) (j.2.obj L)).symm.mop

abbrev backCross (X Y : D) := (e.functor.obj X).2.β (e.functor.obj Y).1

abbrev crossOut (L : I → D) (i j : FusionTree I × FusionTree I) :
    (Fc).obj (pairAt L i) ⊗ (Fc).obj (pairAt L j) ≅ (Fc).obj (pairAt L j) ⊗ (Fc).obj (pairAt L i) :=
  (backCross e (i.1.obj L) (j.1.obj L)).prod (backCross e (i.2.obj L) (j.2.obj L)).symm.mop

omit [e.functor.Linear ℂ] in
theorem back_cross (X Y : D) :
    μ (base e) X Y ≫ (base e).map (β_ X Y).hom =
      (backCross e X Y).hom ≫ μ (base e) Y X := by
  unfold base
  erw [comp_μ,comp_μ,Center.forget_μ,Center.forget_μ,Category.id_comp,Category.id_comp]
  exact congrArg (fun g => g.f) (Functor.LaxBraided.braided (F := e.functor) X Y)

omit [e.functor.Linear ℂ] in
theorem cross_compare :
    μ (Fc) (pairAt L i) (pairAt L j) ≫ (Fc).map (crossIn L i j).hom =
      (crossOut e L i j).hom ≫ μ (Fc) (pairAt L j) (pairAt L i) :=
  Prod.ext (back_cross e (i.1.obj L) (j.1.obj L))
    (congrArg Quiver.Hom.mop (ExteriorFunctor.inverse_transfer (base e)
      (β_ (i.2.obj L) (j.2.obj L)) (backCross e _ _) (back_cross e _ _)))

def crossing (L : I → D) (i : FusionTree I × FusionTree I) :
    HalfBraiding (pureObj (T) e L i) :=
  MatrixCrossing.half (e.functor.obj (i.1.obj L)) (CenterOpposite.obj (e.functor.obj (i.2.obj L)))

omit [e.functor.Linear ℂ] [e.functor.Braided] [BraidedCategory D] in
theorem crossing_map :
    μ (T).tensor.obj ((Fc).obj (pairAt L i)) ((Fc).obj (pairAt L j)) ≫
      (T).tensor.obj.map (crossOut e L i j).hom =
    ((crossing e L i).β (pureObj (T) e L j)).hom ≫
      μ (T).tensor.obj ((Fc).obj (pairAt L j)) ((Fc).obj (pairAt L i)) :=
  MatrixCrossing.pure (e.functor.obj (i.1.obj L)) (e.functor.obj (j.1.obj L))
    (CenterOpposite.obj (e.functor.obj (i.2.obj L))) (CenterOpposite.obj (e.functor.obj (j.2.obj L)))

variable (c : SumFrame.Crossings L l w)
include c in
theorem central : SourceMark.Central nn (forget S (T) e P) := by
  apply SourceMark.central_of_blocks (crossing e L) (unitSums S P hp hw hz hd h)
    (covers S (T) e P hp hw hz hd h)
  intro i j
  have a := cross_compare e (L := L) i j
  have b := crossing_map e (L := L) i j
  constructor
  · exact swap_good S (T) e P hp hw hz hd h i j _ _ (c.hom _ _) (c.inv _ _) _ _ a b
  · exact swap_good S (T) e P hp hw hz hd h j i _ _ (c.inv _ _) (c.hom _ _) _ _
      (ExteriorFunctor.inverse_transfer (Fc) (crossIn L i j) (crossOut e L i j) a)
      (ExteriorFunctor.inverse_transfer (T).tensor.obj (crossOut e L i j)
        ((crossing e L i).β (pureObj (T) e L j)) b)

end CatLib.Frobenius.CentralLift
