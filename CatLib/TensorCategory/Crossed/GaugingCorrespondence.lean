/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:23:50 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.MarkedTransport
public import CatLib.TensorCategory.Crossed.RecoverGauging

/-! # Gauging and de-equivariantization give inverse bijections

EGNO Theorem 8.24.3. The equivalences respect the marked copy of Rep(G),
the action of the fixed group, all homogeneous components and their
crossings. The grading need not be faithful.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging

open CategoryTheory CrossedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 512

universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)]

/-- The original crossed category represents the reduction class of its
gauging. The witness uses the projection formula for the induced unit. -/
theorem Crossed.isReduction_gauged (X : Crossed.{v,w} k G) :
    X.gauged.IsReduction (Quot.mk _ X) := by
  obtain ⟨τ,b,c,q,e⟩ := X.crossing.exists_crossed_equivalence
  exact ⟨⟨τ,b,c,q⟩,Quot.sound (r := Crossed.Equivalent) e⟩

/-- De-equivariantizing after gauging recovers every crossed class. -/
theorem deequivariantize_equivariantize (x : CrossedClasses.{v,w} k G) :
    deequivariantize (equivariantize x) = x :=
  Quot.inductionOn x (fun X =>
    (isReduction_deequivariantize X.gauged).unique X.isReduction_gauged)

/-- EGNO 8.24.3. Braided G-crossed fusion categories and braided fusion
categories with a marked Tannakian copy of Rep(G) correspond bijectively
up to equivalence. The inverse uses the right modules over the image of
the function algebra. -/
def correspondence (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)] : CrossedClasses.{v,w} k G ≃ MarkedClasses.{v,w} k G where
  toFun := equivariantize
  invFun := deequivariantize
  left_inv := deequivariantize_equivariantize
  right_inv := equivariantize_deequivariantize

end CatLib.Gauging
