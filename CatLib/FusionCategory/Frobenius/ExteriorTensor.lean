/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:50:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorSums
public import CatLib.FusionCategory.Frobenius.SumAssociators

/-! # Integral comparison between tensor products and exterior sums -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Module Limits
open scoped NNReal Classical TensorProduct CategoryTheory.Prod
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C E : Type 1} [Category.{0} C] [Category.{0} E]
    [FusionCategory k C] [FusionCategory k E]
    {I S : Type}
    (T : DeligneTensorProduct.{0,1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal] (L : I → C)
local notation "J" => T.tensor.obj

namespace Exterior
variable {L} {X Y Z U : C}
    (x : SumFrame L X) (y : SumFrame L Y) (z : SumFrame L Z) (u : SumFrame L U)
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice k L d} {w : AbsoluteValue k ℝ≥0}
open SumFrame
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
variable {p : PivotalStructure C} {c : k} {ar : S → Arrow L} (h : WordLattice p c ar w l)
include h

theorem leaf_tensor (a b d g : FusionTree I) :
    (lattice T l).sizes w (node (leaf (a,b)) (leaf (d,g))) (leaf (node a d,node g b))
      (μ (J) (a.obj L,mop (b.obj L)) (d.obj L,mop (g.obj L))) ≤ 1 := by
  rw [size]
  let A := layout T L (node (leaf (a,b)) (leaf (d,g)))
  let B := layout T L (leaf (node a d,node g b))
  have e : A.map B (𝟙 _) (𝟙 _) = μ (J) (a.obj L,mop (b.obj L)) (d.obj L,mop (g.obj L)) := by
    let X := (a.obj L,mop (b.obj L))
    let Y := (d.obj L,mop (g.obj L))
    change ((𝟙 ((J).obj X) ⊗ₘ 𝟙 ((J).obj Y)) ≫ μ (J) X Y) ≫ (J).map (𝟙 (X ⊗ Y)) ≫ 𝟙 _ = _
    rw [id_tensorHom_id,Category.id_comp,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  rw [← e]
  exact (A.map_le B l w _ _).trans (mul_le_one' (h.id _) (h.id _))

theorem leaf_split (a b d g : FusionTree I) :
    (lattice T l).sizes w (leaf (node a d,node g b)) (node (leaf (a,b)) (leaf (d,g)))
      (δ (J) (a.obj L,mop (b.obj L)) (d.obj L,mop (g.obj L))) ≤ 1 := by
  rw [size]
  let A := layout T L (node (leaf (a,b)) (leaf (d,g)))
  let B := layout T L (leaf (node a d,node g b))
  have e : B.map A (𝟙 _) (𝟙 _) = δ (J) (a.obj L,mop (b.obj L)) (d.obj L,mop (g.obj L)) := by
    let X := (a.obj L,mop (b.obj L))
    let Y := (d.obj L,mop (g.obj L))
    change 𝟙 _ ≫ (J).map (𝟙 (X ⊗ Y)) ≫ δ (J) X Y ≫ (𝟙 ((J).obj X) ⊗ₘ 𝟙 ((J).obj Y)) = _
    rw [id_tensorHom_id,Category.id_comp,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  rw [← e]
  exact (B.map_le A l w _ _).trans (mul_le_one' (h.id _) (h.id _))

variable [IsAlgClosed k] (hp : p.IsSpherical) (hw : IsNonarchimedean w)
include hp hw

theorem sums_tensor :
    norm (tensor (sums T x y) (sums T z u)) (sums T (tensor x z) (tensor u y))
      (lattice T l) w (μ (J) (X,mop Y) (Z,mop U)) ≤ 1 := by
  apply by_columns _ _ (Exterior.word_lattice T hp hw h)
  intro i
  let q := pair (sums T x y) (sums T z u) i
  let a := pair x y q.1
  let b := pair z u q.2
  refine ⟨(pair (tensor x z) (tensor u y)).symm
    ((pair x z).symm (a.1,b.1),(pair u y).symm (b.2,a.2)),?_⟩
  dsimp only [SumFrame.tensor,sums]
  erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨_,leaf_tensor T h (x.label a.1) (y.label a.2) (z.label b.1) (u.label b.2),
    μ_natural (J) (x.ι a.1 ×ₘ (y.ι a.2).mop) (z.ι b.1 ×ₘ (u.ι b.2).mop)⟩

theorem sums_split :
    norm (sums T (tensor x z) (tensor u y)) (tensor (sums T x y) (sums T z u))
      (lattice T l) w (δ (J) (X,mop Y) (Z,mop U)) ≤ 1 := by
  apply by_columns _ _ (Exterior.word_lattice T hp hw h)
  intro i
  let q := pair (tensor x z) (tensor u y) i
  let a := pair x z q.1
  let b := pair u y q.2
  refine ⟨(pair (sums T x y) (sums T z u)).symm
    ((pair x y).symm (a.1,b.2),(pair z u).symm (a.2,b.1)),?_⟩
  dsimp only [SumFrame.tensor,sums]
  erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨_,leaf_split T h (x.label a.1) (y.label b.2) (z.label a.2) (u.label b.1),
    (δ_natural (J) (x.ι a.1 ×ₘ (y.ι b.2).mop) (z.ι a.2 ×ₘ (u.ι b.1).mop)).symm⟩

end Exterior
end CatLib.Frobenius.FusionTree
