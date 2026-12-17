/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:49:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorBounds
public import CatLib.FusionCategory.Frobenius.ExteriorTest

/-! # The exterior lattice with independent words on each side

Leaves may have unrelated lengths. The product comparison at each
internal node is built into the coordinates.
-/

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

abbrev Words (I : Type) := FusionTree (FusionTree I × FusionTree I)

def line (i : FusionTree I × FusionTree I) : E :=
  (J).obj (i.1.obj L, mop (i.2.obj L))

def layout : ∀ x : Words I, Box T L (x.obj (line T L))
  | .leaf i => ⟨i.1,i.2,Iso.refl _⟩
  | .node x y => (layout x).tensor (layout y)

variable {L} {d : FusionTree I × FusionTree I → ℕ} (l : Lattice k L d) (w : AbsoluteValue k ℝ≥0)

def slots (d : FusionTree I × FusionTree I → ℕ) (s : Words I × Words I) :=
  d ((layout T L s.1).x,(layout T L s.2).x) * d ((layout T L s.1).y,(layout T L s.2).y)

def lattice : Lattice k (line T L) (slots T (L := L) d) :=
  fun x y => ((layout T L x).basis (layout T L y) l).reindex finProdFinEquiv

theorem size (x y : Words I) (f : x.obj (line T L) ⟶ y.obj (line T L)) :
    (lattice T l).sizes w x y f =
      basisSize w ((layout T L x).basis (layout T L y) l) f := by
  let b := (layout T L x).basis (layout T L y) l
  change basisSize w (b.reindex finProdFinEquiv) f = basisSize w b f
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    simpa using basisSize.coord w b f (finProdFinEquiv.symm i)
  · apply Finset.sup_le
    intro i _
    simpa using basisSize.coord w (b.reindex finProdFinEquiv) f (finProdFinEquiv i)

structure Pure where
  src : Words I
  tgt : Words I
  f : (layout T L src).x.obj L ⟶ (layout T L tgt).x.obj L
  g : (layout T L src).y.obj L ⟶ (layout T L tgt).y.obj L
  hf : l.sizes w (layout T L src).x (layout T L tgt).x f ≤ 1
  hg : l.sizes w (layout T L src).y (layout T L tgt).y g ≤ 1

def moves (s : Pure T l w) : Arrow (line T L) :=
  ⟨s.src,s.tgt,(layout T L s.src).map (layout T L s.tgt) s.f s.g⟩

variable {l w} [IsAlgClosed k] {p : PivotalStructure C} {δ : k} {ar : S → Arrow L}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (h : WordLattice p δ ar w l)

include hp hw h in
theorem word_lattice :
    WordLattice (delignePivotal k T p) (δ ^ 2) (moves T l w) w (lattice T l) where
  id x := by rw [size]; exact (layout T L x).id_le h
  comp x y z f g := by
    rw [size,size,size]
    exact (layout T L x).comp_le (layout T L y) (layout T L z) h hw f g
  tensor x y z t f g := by
    rw [size,size,size]
    exact (layout T L x).tensor_le (layout T L y) (layout T L z) (layout T L t) h hw f g
  trace x y f g := by
    rw [size,size]
    exact (layout T L x).trace_le (layout T L y) h hw hp f g
  test x y f hf := by
    obtain ⟨g,hg,ht⟩ := (layout T L x).test (layout T L y) h hp f hf
    refine ⟨g,?_,?_⟩
    · rw [size]; exact hg
    · rw [size,size]; exact ht
  fixed s := by
    rw [size]
    exact ((layout T L s.src).map_le (layout T L s.tgt) l w s.f s.g).trans
      (mul_le_one' s.hf s.hg)

end Exterior
end CatLib.Frobenius.FusionTree
