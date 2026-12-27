/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:56:03 +08:00
-/
import CatLib.AlgebraicTopology.ClassifyingSpace

/-! # Geometric realization of nerves and based homotopy -/

open CategoryTheory Simplicial CatLib
open scoped Topology

universe u v

variable (G : Type u) [Group G]

example : PathConnectedSpace (nerveClassifyingSpace G).right :=
  nerveClassifyingSpace.pathConnected G

example : Nonempty (π_ 1 (nerveClassifyingSpace G).right (nerveClassifyingSpace G).pt ≃* G) :=
  nerveClassifyingSpace.fundamentalGroup G

example {D : Type u} [Groupoid.{v} D] (b : (nerve D) _⦋0⦌) (n : ℕ) :
    Subsingleton (HomotopyGroup.Pi (n + 2) (SSet.pointedRealization b).right
      (SSet.pointedRealization b).pt) :=
  nerve.subsingleton_pi b n

example {X Y : PointedTopCat.{u}} (f g : X ⟶ Y) :
    PointedTopCat.homotopyClass f = PointedTopCat.homotopyClass g ↔
      f.right.hom.HomotopicRel g.right.hom {X.pt} :=
  PointedTopCat.homotopyClass_eq_iff f g

#print axioms SSet.exists_quot_equiv_pointedHomotopyClasses
#print axioms SSet.eq_iff_exists_homotopy_along
#print axioms SSet.nonempty_pi_mulEquiv
#print axioms nerveClassifyingSpace.fundamentalGroup
#print axioms nerve.subsingleton_pi
