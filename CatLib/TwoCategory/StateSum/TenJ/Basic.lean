/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:54:22 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Tensor
public import CatLib.TwoCategory.Fusion

/-! # The five associator spaces of a labelled 4-simplex

See Douglas–Reutter, *Fusion 2-categories and a state-sum invariant
for 4-manifolds*, Notation 3.3.4 and Definition 3.3.6
(https://arxiv.org/abs/1812.11933). The 2-cells are arbitrary. Even
the 1-cell labels need not be simple to form the local diagram.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] (G : MonoidStructure B)

/-- Edge objects and oriented triangle 1-cells on an ordered tetrahedron. -/
structure Tetra where
  e01 : B
  e12 : B
  e23 : B
  e02 : B
  e13 : B
  e03 : B
  t012 : G.obj e01 e12 ⟶ e02
  t013 : G.obj e01 e13 ⟶ e03
  t023 : G.obj e02 e23 ⟶ e03
  t123 : G.obj e12 e23 ⟶ e13

/-- Ten edge objects and ten triangle morphisms. Edge and triangle
indices increase in the local vertex order, independently of orientation. -/
structure Simplex where
  e01 : B
  e12 : B
  e23 : B
  e34 : B
  e02 : B
  e13 : B
  e24 : B
  e03 : B
  e14 : B
  e04 : B
  t012 : G.obj e01 e12 ⟶ e02
  t013 : G.obj e01 e13 ⟶ e03
  t014 : G.obj e01 e14 ⟶ e04
  t023 : G.obj e02 e23 ⟶ e03
  t024 : G.obj e02 e24 ⟶ e04
  t034 : G.obj e03 e34 ⟶ e04
  t123 : G.obj e12 e23 ⟶ e13
  t124 : G.obj e12 e24 ⟶ e14
  t134 : G.obj e13 e34 ⟶ e14
  t234 : G.obj e23 e34 ⟶ e24

variable {G}

namespace Tetra
variable (q : Tetra G)

/-- The common input object `(01 ⊗ 12) ⊗ 23`. -/
abbrev input := G.obj (G.obj q.e01 q.e12) q.e23

/-- Contract the first pair first. -/
abbrev left : q.input ⟶ q.e03 := G.R q.t012 q.e23 ≫ q.t023

/-- Contract the last pair first. -/
abbrev right : q.input ⟶ q.e03 := (G.α q.e01 q.e12 q.e23 ≫ G.L q.e01 q.t123) ≫ q.t013

/-- The positive space `V⁺ = Hom(left, right)`. -/
abbrev Pos := q.left ⟶ q.right

/-- The negative space `V⁻ = Hom(right, left)`. -/
abbrev Neg := q.right ⟶ q.left

end Tetra

namespace Simplex
variable (s : Simplex G)

/-- The face opposite vertex 4. -/
abbrev q0123 : Tetra G :=
  ⟨s.e01,s.e12,s.e23,s.e02,s.e13,s.e03,s.t012,s.t013,s.t023,s.t123⟩

/-- The face opposite vertex 2. -/
abbrev q0134 : Tetra G :=
  ⟨s.e01,s.e13,s.e34,s.e03,s.e14,s.e04,s.t013,s.t014,s.t034,s.t134⟩

/-- The face opposite vertex 0. -/
abbrev q1234 : Tetra G :=
  ⟨s.e12,s.e23,s.e34,s.e13,s.e24,s.e14,s.t123,s.t124,s.t134,s.t234⟩

/-- The face opposite vertex 3. -/
abbrev q0124 : Tetra G :=
  ⟨s.e01,s.e12,s.e24,s.e02,s.e14,s.e04,s.t012,s.t014,s.t024,s.t124⟩

/-- The face opposite vertex 1. -/
abbrev q0234 : Tetra G :=
  ⟨s.e02,s.e23,s.e34,s.e03,s.e24,s.e04,s.t023,s.t024,s.t034,s.t234⟩

/-- Common input for the 4-simplex, associated to the left. -/
abbrev input := G.obj s.q0123.input s.e34

/-- Contract the first two factors. -/
abbrev first : s.input ⟶ s.q0234.input := G.R (G.R s.t012 s.e23) s.e34

/-- Contract the middle two factors. -/
abbrev middle : s.input ⟶ s.q0134.input :=
  G.R (G.α s.e01 s.e12 s.e23 ≫ G.L s.e01 s.t123) s.e34

/-- Contract the final two factors. -/
abbrev last : s.input ⟶ s.q0124.input :=
  G.α (G.obj s.e01 s.e12) s.e23 s.e34 ≫ G.L (G.obj s.e01 s.e12) s.t234

/-- Expose the final three factors for a face of type `1234`. -/
abbrev shift : s.input ⟶ G.obj s.e01 s.q1234.input :=
  G.R (G.α s.e01 s.e12 s.e23) s.e34 ≫ G.α s.e01 (G.obj s.e12 s.e23) s.e34

/-- The five vertices of the pentagon, in the positive direction.
The disjoint contraction is represented by contracting `012` first. -/
abbrev start := s.first ≫ s.q0234.left
abbrev second := s.middle ≫ s.q0134.left
abbrev third := s.middle ≫ s.q0134.right
abbrev fourth := s.last ≫ s.q0124.right
abbrev fifth := s.first ≫ s.q0234.right

end Simplex
end CatLib.TwoCategory.StateSum.TenJ
