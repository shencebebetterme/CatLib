/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:56:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralTensor
public import CatLib.FusionCategory.Frobenius.CentralWiring
public import CatLib.FusionCategory.Frobenius.PullDualJoin

/-! # Compatible integral lifts of the entire sequence of diagonal joins -/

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

open DiagonalObject
variable {s : FusionTree I} (v : s.obj L ≅ 𝟙_ D) (ac : SumFrame.Associators L l w)
    (ub : SumFrame.Unitors s v l w) (t : ∀ i, Partner L i) (ct : SumFrame.DualBounds t v l w)
include ac ub ct in
theorem good_join :
    SourceMark.Good (norm S P hp hw hz hd h)
      ((pairMark S T e P x t).tensor (pairMark S T e P y t))
      (pairMark S T e P (SumFrame.product e.inverse y x) t) (join ℂ T A.1 B.1) := by
  have g := good_tensor S T e P hp hw hz hd h (SumFrame.dualImage e.inverse t A x) x
    (SumFrame.dualImage e.inverse t B y) y
  have b := SumFrame.mapped_dual_join e.inverse y x v h hw ac ub t ct
  have u := SumFrame.mapped_id e.inverse (SumFrame.product e.inverse y x) h
  have k := good_pair S T e P hp hw hz hd h _ _ _ _ (rightDualTensorIso B A).inv (𝟙 (B ⊗ A)) b u
  rw [centerTensorDual_inv] at k
  exact SourceMark.comp _ g k

def powers (x : SumFrame L (e.inverse.obj A)) : ∀ i, SumFrame L (e.inverse.obj (power A i))
  | 0 => x
  | i + 1 => SumFrame.product e.inverse (powers x i) x

variable [Fintype (SimpleClass C)]
    (a : SumFrame L (e.inverse.obj (SourceMark.start C)))
    (b : SumFrame L (e.inverse.obj (centralGenerator C)))
    (c : SumFrame L (e.inverse.obj (𝟙_ (Center C))))
    (j : ∀ i : SimpleClass (Center C), SumFrame L (e.inverse.obj i.rep))

include ac ub ct in
theorem steps :
    (wiring S T e P t (powers e a) b c j).Steps (norm S P hp hw hz hd h) :=
  fun i => good_join S T e P hp hw hz hd h a (powers e a i) v ac ub t ct

end CatLib.Frobenius.CentralLift
