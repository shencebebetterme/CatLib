/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:21:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RibbonPairings
public import CatLib.FusionCategory.Frobenius.InverseTwist

/-! # Integral duality in both orders on every graded word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {I S : Type} {L : I → C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

open PivotalTransport
namespace SumFrame
variable (t : ∀ i, Partner L i) {u : FusionTree I} (v : u.obj L ≅ 𝟙_ C) (r : RibbonStructure C)

structure TwoSided (a : Lattice k L d) (w : AbsoluteValue k ℝ≥0) extends DualBounds t v a w where
  reverseCup : ∀ i, a.sizes w u (node (t i).word i)
    (v.hom ≫ (turn r (t i).duality).backward.coevaluation') ≤ 1
  reverseEval : ∀ i, a.sizes w (node i (t i).word) u
    ((turn r (t i).duality).backward.evaluation' ≫ v.inv) ≤ 1

variable (h : WordLattice p δ ar w a) (c : Crossings L a w) (b : DualBounds t v a w)
    (hr : ∀ i, a.sizes w i i (r.θ.hom.app (i.obj L)) ≤ 1)
    (hi : ∀ i, a.sizes w i i (r.θ.inv.app (i.obj L)) ≤ 1)

include h c b hr hi in
theorem two_sided : TwoSided t v r a w where
  toDualBounds := b
  reverseCup i := by
    let j := (t i).word
    change a.sizes w u (node j i) (v.hom ≫ ((t i).duality.coevaluation' ≫
      (β_ (j.obj L) (i.obj L)).inv) ≫ j.obj L ◁ r.θ.inv.app (i.obj L)) ≤ 1
    rw [← Category.assoc,← Category.assoc,← id_tensorHom]
    exact (h.comp u (node j i) (node j i) _ _).trans (mul_le_one'
      ((h.comp u (node i j) (node j i) _ _).trans (mul_le_one' (b.cup i) (c.inv j i)))
      ((h.tensor j j i i _ _).trans (mul_le_one' (h.id j) (hi i))))
  reverseEval i := by
    let j := (t i).word
    change a.sizes w (node i j) u ((r.θ.hom.app (i.obj L) ▷ j.obj L ≫
      (β_ (i.obj L) (j.obj L)).hom ≫ (t i).duality.evaluation') ≫ v.inv) ≤ 1
    rw [Category.assoc,Category.assoc,← MonoidalCategory.tensorHom_id]
    exact (h.comp (node i j) (node i j) u _ _).trans (mul_le_one'
      ((h.tensor i i j j _ _).trans (mul_le_one' (hr i) (h.id j)))
      ((h.comp (node i j) (node j i) u _ _).trans (mul_le_one' (c.hom i j) (b.eval i))))

end SumFrame
end CatLib.Frobenius.FusionTree
