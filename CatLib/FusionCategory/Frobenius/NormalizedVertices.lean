/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:52:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeTransition

/-! # Fixed unit vertices and varying lattice vertices

On either unit input retain the reference unitor. On every other
input use the lattice basis, numbered by the allowed slots. The
resulting tree frames still give bounded comparison matrices.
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

variable {v : I → I → I → Type} [∀ i j l, Fintype (v i j l)]
    (hl : Function.Bijective (fun i => SimpleClass.of (L i)))
    (a : I) (b : Vertices (k := k) L v) (e : ∀ i j l, Vertex d i j l ≃ v i j l)

def normalized (l : Lattice k L d) : Vertices (k := k) L v :=
  fun i j => if i = a ∨ j = a then b i j else
    fromBases hl fun t => (l (leaf t) (node (leaf i) (leaf j))).reindex (e i j t)

theorem reindex_projection {S X : C} [Simple S] {J K : Type} [Fintype J] [Fintype K]
    (q : Basis J k (S ⟶ X)) (r : J ≃ K) (j : K) :
    projection (q.reindex r) j = projection q (r.symm j) := by
  unfold projection
  congr 1

def UnitBounds (r : ℕ → Sizes L) := ∀ i j, i = a ∨ j = a → ∀ t z,
  Bounded r (leaf t) (node (leaf i) (leaf j)) (fun _ => (b i j).col t z) ∧
    Bounded r (node (leaf i) (leaf j)) (leaf t) (fun _ => (b i j).row t z)

def VertexBounds (r : ℕ → Sizes L) (u : ℕ → Vertices (k := k) L v) :=
  ∀ i j t z, Bounded r (leaf t) (node (leaf i) (leaf j)) (fun n => (u n i j).col t z) ∧
    Bounded r (node (leaf i) (leaf j)) (leaf t) (fun n => (u n i j).row t z)

theorem normalized_bounds (l : ℕ → Lattice k L d) (p : PivotalStructure C)
    (hb : UnitBounds a b (fun n => (l n).sizes w)) {δ : k} (hδ : δ ≠ 0)
    (hi : ∀ x y, ∀ᶠ n in atTop, basisSize w ((l n x y).tensorProduct (l n y x))
      (δ • inversePairing p (l n x y)) ≤ 1) :
    VertexBounds (fun n => (l n).sizes w) (fun n => normalized hl a b e (l n)) := by
  intro i j t z
  by_cases h : i = a ∨ j = a
  · simp only [normalized,ite_eq_left h]
    exact hb i j h t z
  · simp only [normalized,ite_eq_right h,fromBases,Basis.reindex_apply,reindex_projection]
    exact ⟨vertex_col hl l i j t ((e i j t).symm z),
      vertex_row hl l p hδ hi i j t ((e i j t).symm z)⟩

theorem compare_normalized (base : Lattice k L d) (p : PivotalStructure C)
    (g : ℕ → GroupTuple d k)
    (hr : StageBounds (fun n => (base.move (g n)).sizes w))
    (ht : TraceBound p w (fun n => base.move (g n)))
    (hb : UnitBounds a b (fun n => (base.move (g n)).sizes w))
    {δ : k} (hδ : δ ≠ 0)
    (hi : ∀ x y, ∀ᶠ n in atTop, let l := base.move (g n)
      basisSize w ((l x y).tensorProduct (l y x)) (δ • inversePairing p (l x y)) ≤ 1) :
    Compared w g (fun n => treeChange hl.1 base (numbering hl.1 base b)
      (normalized hl a b e (base.move (g n)))) := by
  have h := normalized_bounds hl a b e (fun n => base.move (g n)) p hb hδ hi
  exact compare hl.1 base p g _ _ hr (fun i j t z => (h i j t z).1)
    (fun i j t z => (h i j t z).2) ht

end FusionTree
end CatLib.Frobenius
