/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:53:17 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Paths
public import CatLib.Models.VerlindeTwo.Schur
public import CatLib.Models.VerlindeTwo.Fusion

/-! # Scalar path matrices and orthogonal projections

All four channel maps are quantum intertwiners. Schur's lemma therefore
identifies the computed highest-vector entry with the *whole* matrix
on the output module, and different outputs have zero overlap.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Weight Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d u v : Weight)

include hq in
theorem orthogonal (h : c ≠ d) : proj q a b c * inc q a b d = 0 :=
  disjoint hq c d h _ ((proj_morphism hq a b c).comp (inc_morphism hq a b d))

include hq in
theorem different_outputs (e : Weight) (h : e ≠ d) : pathMatrix q a b c d e u v = 0 :=
  disjoint hq e d h _ (path_intertwines hq _ _ _ _ _ _ _)

include hq in
theorem path_scalar :
    pathMatrix q a b c d d u v = overlap q a b c d u v • 1 := by
  rw [schur hq d _ (path_intertwines hq a b c d d u v), path_highest]

/-- The forward matrix of the fusion category is the change of fusion
tree obtained by composing the quantum inclusions and projections. -/
theorem recoupling_on_modules (h₁ : channel a b u) (h₂ : channel u c d)
    (h₃ : channel b c v) (h₄ : channel a v d) :
    pathMatrix q a b c d d u v = (quantumRecoupling hq).F
      (label a) (label b) (label c) (label d) (label u,(),()) (label v,(),()) • 1 := by
  rw [path_scalar hq, quantumRecoupling_F,changeOfBasis]
  simp [coefficient,h₁,h₂,h₃,h₄]

end CatLib.VerlindeTwo
