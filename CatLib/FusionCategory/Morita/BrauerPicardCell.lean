/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:07:49 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardCoherence

/-!
# Tetrahedra of invertible bimodules

A tetrahedron remembers an actual balanced isomorphism with the two
outer linearities. On an ordered vertex set the edges, triangles and
tetrahedra can be specified before imposing a pentagon or any unit law.

Adapted from quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
universe u

variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {M N Q L R P : BrauerPicard k C}

/-- A tetrahedron over four specified triangles. -/
abbrev Cell (U : Pairing M N L) (V : Pairing L Q P) (W : Pairing N Q R) (S : Pairing M R P) :=
  {e : U.tensor.obj.tripleLeft V.tensor.obj ≅ W.tensor.obj.tripleRight S.tensor.obj //
    BalancedBifunctor.IsReassociation U.outer V.outer W.outer S.outer e}

/-- A compatible choice of simplicial data through dimension three. -/
structure PreSimplex (k : Type u) [Field k] (C : Type (u+1)) [Category.{u} C]
    [FusionCategory k C] (ι : Type) [Preorder ι] where
  edge (i j : ι) (h : i ≤ j) : BrauerPicard k C
  triangle {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    Pairing (edge i j p) (edge j l q) (edge i l (p.trans q))
  tetrahedron {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    Cell (triangle p q) (triangle (p.trans q) r) (triangle q r) (triangle p (q.trans r))

theorem nonempty_cell_iff [IsAlgClosed k] [CharZero k]
    (U : Pairing M N L) (V : Pairing L Q P) (W : Pairing N Q R) (S : Pairing M R P) :
    Nonempty (Cell U V W S) ↔
      ofProduct U ▷ Q ≫ ofProduct V = (α_ M N Q).hom ≫ M ◁ ofProduct W ≫ ofProduct S :=
  nonempty_subtype.trans (reassociation_iff U V W S)

end CatLib.BrauerPicard
