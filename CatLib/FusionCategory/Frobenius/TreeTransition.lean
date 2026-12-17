/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:50:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeLattice

/-! # Bounded denominators in both directions on every word Hom space

The reference basis numbers the matrix units once. The matrices at
all other stages use that same numbering. The two bounds use only
the eventual estimates for operations on fixed words, the trace
pairing and its scaled inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module TreeFrame
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

namespace FusionTree
variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {k : Type} [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    {d : FusionTree I × FusionTree I → ℕ} {w : AbsoluteValue k ℝ≥0}
open Filter Reynolds

variable {v : I → I → I → Type} [∀ i j l, Fintype (v i j l)]

abbrev Vertices (L : I → C) (v : I → I → I → Type)
    [∀ i j l, Fintype (v i j l)] := ∀ i j, TreeFrame L (L i ⊗ L j) (v i j)

abbrev Numbering (d : FusionTree I × FusionTree I → ℕ) (v : I → I → I → Type) :=
  ∀ x y : FusionTree I, Pairs (x.slots v) (y.slots v) ≃ Fin (d (x,y))

variable (hl : Function.Injective (fun i => SimpleClass.of (L i))) (base : Lattice k L d)

def numbering (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (base : Lattice k L d) (u : Vertices (k := k) L v) : Numbering d v :=
  fun x y => Basis.indexEquiv ((x.frame k hl u).basis k hl (y.frame k hl u)) (base x y)

def treeChange (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (base : Lattice k L d) (e : Numbering d v) (u : Vertices (k := k) L v) : GroupTuple d k :=
  fun z => transition (((z.1.frame k hl u).basis k hl (z.2.frame k hl u)).reindex (e z.1 z.2))
    (base z.1 z.2)

def Compared (w : AbsoluteValue k ℝ≥0) (g t : ℕ → GroupTuple d k) :=
  (∀ i a b, ∃ M, ∀ᶠ n in atTop, w (((g n * (t n)⁻¹) i).val a b) ≤ M) ∧
   ∀ i a b, ∃ M, ∀ᶠ n in atTop, w (((g n * (t n)⁻¹) i).inv a b) ≤ M

def TraceBound (p : PivotalStructure C) (w : AbsoluteValue k ℝ≥0) (l : ℕ → Lattice k L d) :=
  ∀ x y, ∀ᶠ n in atTop, ∀ f g,
    w (comparisonTrace k p.iso (x.obj L) (f ≫ g)) ≤
      (l n).sizes w x y f * (l n).sizes w y x g

theorem compare (p : PivotalStructure C) (g : ℕ → GroupTuple d k)
    (e : Numbering d v) (u : ℕ → Vertices (k := k) L v)
    (hr : StageBounds (fun n => (base.move (g n)).sizes w))
    (hc : ∀ i j l t, Bounded (fun n => (base.move (g n)).sizes w)
      (leaf l) (node (leaf i) (leaf j)) (fun n => (u n i j).col l t))
    (hp : ∀ i j l t, Bounded (fun n => (base.move (g n)).sizes w)
      (node (leaf i) (leaf j)) (leaf l) (fun n => (u n i j).row l t))
    (ht : TraceBound p w (fun n => base.move (g n))) :
    Compared w g (fun n => treeChange hl base e (u n)) := by
  let l (n : ℕ) := base.move (g n)
  have tr (n : ℕ) (x y : FusionTree I) : g n (x,y) = transition (l n x y) (base x y) :=
    (transition_change (base x y) (g n (x,y))).symm
  constructor
  · rintro ⟨x,y⟩ i j
    obtain ⟨M,hM⟩ := bounded_units k hl u hr hc hp x y ((e x y).symm j)
    refine ⟨M,?_⟩
    filter_upwards [hM] with n hn
    rw [Pi.mul_apply, tr, Pi.inv_apply, treeChange, transition_div]
    exact (forward_bound k hl _ _ w (e x y) (l n x y) i j).trans hn
  · rintro ⟨x,y⟩ i j
    let z := (e x y).symm i
    obtain ⟨M,hM⟩ := bounded_units k hl u hr hc hp y x (opposite z)
    refine ⟨w (pivotalDimension k p (L z.1))⁻¹ * M,?_⟩
    filter_upwards [hM,ht x y] with n hn htr
    rw [Pi.mul_apply,tr,Pi.inv_apply,treeChange,transition_div]
    exact (reverse_bound k hl _ _ p w (e x y) (l n x y) (l n y x) htr i j).trans
      (mul_le_mul_right hn _)

theorem compare_lattices (hl : Function.Bijective (fun i => SimpleClass.of (L i)))
    (p : PivotalStructure C) (g : ℕ → GroupTuple d k)
    (hr : StageBounds (fun n => (base.move (g n)).sizes w))
    (ht : TraceBound p w (fun n => base.move (g n)))
    {δ : k} (hδ : δ ≠ 0)
    (hi : ∀ x y, ∀ᶠ n in atTop, let a := base.move (g n)
      basisSize w ((a x y).tensorProduct (a y x)) (δ • inversePairing p (a x y)) ≤ 1) :
    Compared w g (fun n => treeChange hl.1 base (numbering hl.1 base (base.vertex hl))
      ((base.move (g n)).vertex hl)) := by
  let a (n : ℕ) := base.move (g n)
  exact compare hl.1 base p g _ (fun n => (a n).vertex hl) hr (vertex_col hl a)
    (vertex_row hl a p hδ hi) ht

end FusionTree
end CatLib.Frobenius
