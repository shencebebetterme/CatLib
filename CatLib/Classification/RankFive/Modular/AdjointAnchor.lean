/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:54:27 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointHecke
public import CatLib.FusionCategory.Braid.Tower.Monoidal

/-! # Matching the vacuum projector in the tensor cube

The projection on the dual channel is affine in the local Hecke
operator. The compression of the two adjacent copies then determines
the projection on the unique tensor-unit summand of the cube.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter BraidTower Strands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X Y : C} {X' Y' : D} [Simple X] [Simple X']
    {b : Parameters} {σ : Shape} (s : LocalRule b X σ) (t : LocalRule b X' σ)
    {v : Retract Y (X ⊗ X)} {w : Retract Y' (X' ⊗ X')}

theorem operator_match {q : ℂ} (n : IsPrimitiveRoot q 7)
    (hs : s.operator = operator q v) (ht : t.operator = operator q w) :
    (pair s t).Matches (v.r ≫ v.i) (w.r ≫ w.i) := by
  have z : (pair s t).Matches s.operator t.operator := operator_on_pair s t
  rw [hs,ht] at z
  have h : q ≠ 0 := n.ne_zero (by decide)
  have hn : 1 + q ≠ 0 := by
    intro e
    have k : q = -1 := by linear_combination e
    have l := n.pow_eq_one
    rw [k] at l
    norm_num at l
  have nz : -(q^2 + q^3) ≠ 0 := by
    rw [neg_ne_zero,show q^2 + q^3 = q^2*(1+q) by ring]
    exact mul_ne_zero (pow_ne_zero _ h) hn
  intro Z Z' P
  exact Matches.cancel nz z (Matches.smul (Matches.one _) _) P

def triple (s : LocalRule b X σ) (t : LocalRule b X' σ) :=
  (pair s t).join (single s t)

theorem triple_coherent : (triple s t).Coherent :=
  Coherent.join (Coherent.join (Coherent.single s t) (Coherent.single s t)) (Coherent.single s t)

theorem anchor {q z : ℂ} (n : IsPrimitiveRoot q 7)
    (hs : s.operator = operator q v) (ht : t.operator = operator q w)
    {u : Retract (𝟙_ C) ((X ⊗ X) ⊗ X)} {u' : Retract (𝟙_ D) ((X' ⊗ X') ⊗ X')}
    (nz : 1 - z ≠ 0)
    (c : leftProjector v ≫ rightProjector v ≫ leftProjector v =
      z • leftProjector v + (1 - z) • unitProjector u)
    (d : leftProjector w ≫ rightProjector w ≫ leftProjector w =
      z • leftProjector w + (1 - z) • unitProjector u') :
    (triple s t).Anchored u u' := by
  have f : (pair s t).Matches (v.r ≫ v.i) (w.r ≫ w.i) := operator_match s t n hs ht
  have g : (triple s t).Matches (leftProjector v) (leftProjector w) := by
    rw [leftProjector,leftProjector,← tensorHom_id,← tensorHom_id]
    exact Matches.tensor f (Matches.one (single s t))
  have r : (triple s t).Matches (rightProjector v) (rightProjector w) :=
    Matches.last (Coherent.single s t) f
  have m : (triple s t).Matches (leftProjector v ≫ rightProjector v ≫ leftProjector v)
      (leftProjector w ≫ rightProjector w ≫ leftProjector w) :=
    Matches.comp g (Matches.comp r g)
  rw [c,d] at m
  intro Z Z' P
  exact Matches.cancel nz m (Matches.smul g z) P

end CatLib.AdjointThreeFour
