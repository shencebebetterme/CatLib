/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:00:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PullDualJoin

/-! # Crossings and twists in sum presentations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]
    [MonoidalCategory D] {I S : Type} {L : I → C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame

variable [BraidedCategory C] {A B : C}
    (i : SumFrame L A) (j : SumFrame L B) (h : WordLattice p δ ar w a)

structure Crossings (L : I → C) {d : FusionTree I × FusionTree I → ℕ} (a : Lattice k L d)
    (w : AbsoluteValue k ℝ≥0) : Prop where
  hom : ∀ s t, a.sizes w (node s t) (node t s) (β_ (s.obj L) (t.obj L)).hom ≤ 1
  inv : ∀ s t, a.sizes w (node t s) (node s t) (β_ (s.obj L) (t.obj L)).inv ≤ 1

variable (b : Crossings L a w)
include b h in
theorem cross_hom : norm (tensor i j) (tensor j i) a w (β_ A B).hom ≤ 1 := by
  apply by_columns _ _ h
  intro l
  let s := pair i j l
  refine ⟨(pair j i).symm (s.2,s.1),?_⟩
  dsimp only [tensor]
  erw [Equiv.apply_symm_apply]
  exact ⟨_,b.hom _ _,BraidedCategory.braiding_naturality _ _⟩

include b h in
theorem cross_inv : norm (tensor j i) (tensor i j) a w (β_ A B).inv ≤ 1 := by
  apply by_columns _ _ h
  intro l
  let s := pair j i l
  refine ⟨(pair i j).symm (s.2,s.1),?_⟩
  dsimp only [tensor]
  erw [Equiv.apply_symm_apply]
  exact ⟨_,b.inv _ _,BraidedCategory.braiding_inv_naturality _ _⟩

variable (r : RibbonStructure C)
    (hr : ∀ u, a.sizes w (leaf u) (leaf u) (r.θ.hom.app (L u)) ≤ 1)
include h b hr

theorem twist_word (s : FusionTree I) :
    a.sizes w s s (r.θ.hom.app (s.obj L)) ≤ 1 := by
  induction s with
  | leaf u => exact hr u
  | node s t ih it =>
    change a.sizes w (node s t) (node s t) (r.θ.hom.app (s.obj L ⊗ t.obj L)) ≤ 1
    rw [r.tensor]
    exact (h.comp (node s t) (node s t) (node s t) _ _).trans (mul_le_one'
      ((h.comp (node s t) (node t s) (node s t) _ _).trans (mul_le_one' (b.hom s t) (b.hom t s)))
      ((h.tensor s s t t _ _).trans (mul_le_one' ih it)))

theorem twist_sum : norm i i a w (r.θ.hom.app A) ≤ 1 := by
  apply by_columns _ _ h
  exact fun l => ⟨l,_,twist_word h b r hr _,r.θ.hom.naturality (i.ι l)⟩

end SumFrame
end CatLib.Frobenius.FusionTree
