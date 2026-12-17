/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:39:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumTensor

/-! # Integral associators on sums of words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C] {X Y Z : C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame

structure Associators (L : I → C) {d : FusionTree I × FusionTree I → ℕ} (a : Lattice k L d)
    (w : AbsoluteValue k ℝ≥0) : Prop where
  hom : ∀ i j t, a.sizes w (node (node i j) t) (node i (node j t))
    (α_ (i.obj L) (j.obj L) (t.obj L)).hom ≤ 1
  inv : ∀ i j t, a.sizes w (node i (node j t)) (node (node i j) t)
    (α_ (i.obj L) (j.obj L) (t.obj L)).inv ≤ 1

variable (x : SumFrame L X) (y : SumFrame L Y) (z : SumFrame L Z)
    (h : WordLattice p δ ar w a) (c : Associators L a w)

include h

theorem by_columns (f : X ⟶ Y)
    (e : ∀ i, ∃ j, ∃ g : (x.label i).obj L ⟶ (y.label j).obj L,
      a.sizes w (x.label i) (y.label j) g ≤ 1 ∧ x.ι i ≫ f = g ≫ y.ι j) :
    norm x y a w f ≤ 1 := by
  rw [norm_le_iff]
  intro i l
  obtain ⟨j,g,hg,he⟩ := e i
  rw [BlockFrame.entry,← Category.assoc,he,Category.assoc]
  refine (h.comp (x.label i) (y.label j) (y.label l) _ _).trans (mul_le_one' hg ?_)
  simpa only [BlockFrame.entry,Category.id_comp] using
    (norm_le_iff _ _ a _ _).mp (identity y h) j l

include c

theorem assoc_hom : norm (tensor (tensor x y) z) (tensor x (tensor y z)) a w
    (α_ X Y Z).hom ≤ 1 := by
  apply by_columns _ _ h
  intro i
  let s := pair (tensor x y) z i
  let t := pair x y s.1
  refine ⟨(pair x (tensor y z)).symm (t.1,(pair y z).symm (t.2,s.2)),?_⟩
  dsimp only [tensor]
  erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨_,c.hom _ _ _,MonoidalCategory.associator_naturality _ _ _⟩

theorem assoc_inv : norm (tensor x (tensor y z)) (tensor (tensor x y) z) a w
    (α_ X Y Z).inv ≤ 1 := by
  apply by_columns _ _ h
  intro i
  let s := pair x (tensor y z) i
  let t := pair y z s.2
  refine ⟨(pair (tensor x y) z).symm ((pair x y).symm (s.1,t.1),t.2),?_⟩
  dsimp only [tensor]
  erw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact ⟨_,c.inv _ _ _,associator_inv_naturality _ _ _⟩

end SumFrame
end CatLib.Frobenius.FusionTree
