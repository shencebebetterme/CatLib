/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:54:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorFunctor

/-! # Norm control and evaluation of lifted pairs -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ExteriorFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k R]
    (S : DeligneTensorProduct.{0,1} k D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E)
    (F : D ⥤ C) [F.Linear k] [PreservesFiniteColimits F]

open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal] [T.tensor.obj.Monoidal] [F.Monoidal]
    {I H : Type} {L : I → D}
    {X Y Z U : D} (x : SumFrame L X) (y : SumFrame L Y)
    (z : SumFrame L Z) (u : SumFrame L U)
    (P : Presentations k (line S L))

abbrev descend : P.Obj ⥤ E := P.eval ⋙ functor S T F

def pair : P.Obj := P.tag _ (sums S x y)

def lift (f : X ⟶ Y) (g : Z ⟶ U) :
    pair S x z P ⟶ pair S y u P :=
  InducedCategory.homMk (exteriorMap S f g)

def image : (descend S T F P).obj (pair S x y P) ≅
    T.tensor.obj.obj (F.obj X,mop (F.obj Y)) :=
  (compare S T F).app (X,mop Y)

omit [S.tensor.obj.Monoidal] [F.Monoidal] [T.tensor.obj.Monoidal] in
theorem natural (f : X ⟶ Y) (g : Z ⟶ U) :
    (descend S T F P).map (lift S x y z u P f g) ≫ (image S T F y u P).hom =
      (image S T F x z P).hom ≫ exteriorMap T (F.map f) (F.map g) :=
  (compare S T F).hom.naturality (f ×ₘ g.mop)

variable [IsAlgClosed k] [Fintype (SimpleClass R)] [∀ i, Simple (L i)]
    (hc : Function.Surjective (fun i => SimpleClass.of (L i)))
    {p : PivotalStructure D} {δ : k} {ar : H → Arrow L} {w : AbsoluteValue k ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)

theorem lift_le (f : X ⟶ Y) (g : Z ⟶ U) :
    (sourceNorm S hc hp hw hz hd h).r (lift S x y z u (presentations S L hc) f g) ≤
      SumFrame.norm x y l w f * SumFrame.norm z u l w g :=
  sums_le S x y z u l w f g

end CatLib.Frobenius.ExteriorFunctor
