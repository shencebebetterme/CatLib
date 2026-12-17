/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:48:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeVertex
public import CatLib.FusionCategory.Frobenius.ProductAverage
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-! # Lattice coordinates for word Hom spaces

A product of general linear groups acts by changes of coordinates
on the fixed reference bases. Restricting these lattices to simple
columns produces the vertex frames and the two path estimates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module TreeFrame
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace FusionTree
variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    {d : FusionTree I × FusionTree I → ℕ} {w : AbsoluteValue k ℝ≥0}
open Filter Reynolds


def change {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module k V]
    (a : Basis J k V) (g : (Matrix J J k)ˣ) : Basis J k V :=
  Basis.ofEquivFun (a.equivFun.trans (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv)

omit [IsAlgClosed k] in
theorem transition_change {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module k V]
    (a : Basis J k V) (g : (Matrix J J k)ˣ) :
    transition (change a g) a = g := by
  apply Units.ext
  ext i j
  change (change a g).repr (a j) i = _
  rw [change,Basis.ofEquivFun_repr_apply,LinearEquiv.trans_apply]
  change (g.val.mulVec (a.equivFun (a j))) i = _
  have he : a.equivFun (a j) = Pi.single j 1 := by
    funext t
    simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
  rw [he, Matrix.mulVec_single_one]
  rfl

abbrev Lattice (k : Type) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (L : I → C) (d : FusionTree I × FusionTree I → ℕ) :=
  ∀ x y : FusionTree I, Basis (Fin (d (x,y))) k (x.obj L ⟶ y.obj L)

def Lattice.move (a : Lattice k L d) (g : GroupTuple d k) : Lattice k L d :=
  fun x y => change (a x y) (g (x,y))

def Lattice.sizes (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) : Sizes L :=
  fun x y => basisSize w (a x y)

abbrev Vertex (d : FusionTree I × FusionTree I → ℕ) (i j l : I) :=
  Fin (d (leaf l,node (leaf i) (leaf j)))

def Lattice.vertex (hl : Function.Bijective (fun i => SimpleClass.of (L i)))
    (a : Lattice k L d) (i j : I) :
    TreeFrame L (L i ⊗ L j) (Vertex d i j) :=
  fromBases hl (fun l => a (leaf l) (node (leaf i) (leaf j)))

variable (hl : Function.Bijective (fun i => SimpleClass.of (L i))) (a : ℕ → Lattice k L d)

theorem vertex_col (i j l : I) (t : Vertex d i j l) :
    Bounded (fun n => (a n).sizes w) (leaf l) (node (leaf i) (leaf j))
      (fun n => ((a n).vertex hl i j).col l t) := by
  refine ⟨1,Eventually.of_forall fun n => ?_⟩
  let b := a n (leaf l) (node (leaf i) (leaf j))
  change basisSize w b (b t) ≤ 1
  apply Finset.sup_le
  intro s _
  rw [Basis.repr_self_apply]
  split <;> simp

theorem vertex_row (p : PivotalStructure C) {δ : k} (hδ : δ ≠ 0)
    (hi : ∀ x y, ∀ᶠ n in atTop, basisSize w ((a n x y).tensorProduct (a n y x))
      (δ • inversePairing p (a n x y)) ≤ 1)
    (i j l : I) (t : Vertex d i j l) :
    Bounded (fun n => (a n).sizes w) (node (leaf i) (leaf j)) (leaf l)
      (fun n => ((a n).vertex hl i j).row l t) := by
  refine ⟨w (pivotalDimension k p (L l)) * (w δ)⁻¹,?_⟩
  filter_upwards [hi (leaf l) (node (leaf i) (leaf j))] with n hn
  exact projection_le _ p w _ hδ hn t

end FusionTree
end CatLib.Frobenius
