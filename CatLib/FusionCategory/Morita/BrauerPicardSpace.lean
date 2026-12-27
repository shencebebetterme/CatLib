/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:29:59 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Third
public import CatLib.FusionCategory.Morita.BrauerPicardNerve

@[expose] public section

/-!
# Homotopy groups of the Brauer–Picard classifying space

The pairings compose up to bimodule isomorphism. A two-sphere
measures a self-equivalence of the regular bimodule, and changing
the associativity isomorphism on a tetrahedron gives a scalar.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*.
-/

noncomputable section

namespace CatLib.BrauerPicard

open CategoryTheory MonoidalCategory Simplicial Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400
set_option synthInstance.maxSize 4096

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

local notation "B" => space k C

theorem fundamentalGroup :
    Nonempty (HomotopyGroup.Pi 1 (B).right (B).pt ≃* Skeleton (BrauerPicard k C)) :=
  (pentagon k C).fundamentalGroup (vertex k C)

theorem second :
    Nonempty (HomotopyGroup.Pi 2 (B).right (B).pt ≃* (Skeleton (Center C))ˣ) :=
  ((pentagon k C).second (vertex k C)).map fun e => e.trans (unitAut k C)

theorem third :
    Nonempty (HomotopyGroup.Pi 3 (B).right (B).pt ≃* kˣ) :=
  (pentagon k C).third (vertex k C)

theorem higher (n : ℕ) (hn : 4 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n (B).right (B).pt) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (pentagon k C).higher (vertex k C) m

end CatLib.BrauerPicard
