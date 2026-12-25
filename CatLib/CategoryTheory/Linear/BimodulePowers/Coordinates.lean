/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:31:02 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Comparison
public import CatLib.CategoryTheory.Linear.BimodulePowers.Contraction


/-! # Multiplicative coordinates on interval diagrams of bimodules

A coordinate sends a product of consecutive intervals to the ordered
product in a fixed algebra. Restriction simply pulls back the vertex
labels. The free diagrams below supply all coordinates used in the
comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}
open CatLib.TensorNerve
variable {S : Type u} [Ring S] [Algebra k S] {m : ℕ}
local notation "𝓑" => Modules k R

variable {X : Strings (Modules k R) n} {r : Fin (n+1) → R →ₐ[k] S}

def glue (X : Strings (Modules k R) n) {i j l : Fin (n+1)} (a : i ≤ j) (b : j ≤ l)
    (x : (X.edge a).X) (y : (X.edge b).X) : (X.edge (a.trans b)).X :=
  underlying (X.mul a b).hom (pair _ _ x y)

structure Coordinates (X : Strings (Modules k R) n) (r : Fin (n+1) → R →ₐ[k] S) where
  read {i j : Fin (n+1)} (a : i ≤ j) : (X.edge a).X →ₗ[k] S
  unit (i : Fin (n+1)) (x : R) : read (le_refl i) (underlying (X.unit i).hom x) = r i x
  mul {i j l : Fin (n+1)} (a : i ≤ j) (b : j ≤ l) (x : (X.edge a).X) (y : (X.edge b).X) :
    read (a.trans b) (glue X a b x y) = read a x * read b y
  reaches {i j : Fin (n+1)} (a : i ≤ j) : ∃ x, read a x = 1

namespace Coordinates

variable (c : Coordinates X r)

def restrict (f : Fin (m+1) →o Fin (n+1)) :
    Coordinates (X.restrict f) (fun i => r (f i)) where
  read a := c.read (f.monotone a)
  unit i := c.unit (f i)
  mul a b := c.mul (f.monotone a) (f.monotone b)
  reaches a := c.reaches (f.monotone a)

theorem read_left {i j : Fin (n+1)} (a : i ≤ j) (u : R) (x : (X.edge a).X) :
    c.read a (left (X.edge a) u x) = r i u * c.read a x := by
  rw [← c.unit, ← c.mul]
  unfold glue
  rw [← pair_left, ← X.left, underlying_comp, ← tensorHom_id, map_pair, underlying_id]

theorem read_right {i j : Fin (n+1)} (a : i ≤ j) (u : R) (x : (X.edge a).X) :
    c.read a (right (X.edge a) u x) = c.read a x * r j u := by
  rw [← c.unit, ← c.mul]
  unfold glue
  rw [← pair_right, ← X.right, underlying_comp, ← id_tensorHom, map_pair, underlying_id]

end Coordinates

theorem glue_prepend {i j l : Fin (n+1)} (a : i ≤ j) (b : j ≤ l)
    (t : X.edge b ⟶ X.edge b) (x : (X.edge a).X) (y : (X.edge b).X) :
    underlying (X.prepend a b t) (glue X a b x y) = glue X a b x (underlying t y) := by
  unfold glue
  rw [← underlying_comp, X.mul_prepend, underlying_comp, ← id_tensorHom, map_pair, underlying_id]

theorem glue_append {i j l : Fin (n+1)} (a : i ≤ j) (b : j ≤ l)
    (t : X.edge a ⟶ X.edge a) (x : (X.edge a).X) (y : (X.edge b).X) :
    underlying (X.append a b t) (glue X a b x y) = glue X a b (underlying t x) y := by
  unfold glue
  rw [← underlying_comp, X.mul_append, underlying_comp, ← tensorHom_id, map_pair, underlying_id]

theorem glue_extend {i j l p : Fin (n+1)} (a : i ≤ j) (b : j ≤ l) (d : l ≤ p)
    (t : X.edge b ⟶ X.edge b) (x : (X.edge a).X) (y : (X.edge b).X) (z : (X.edge d).X) :
    underlying (X.extend a b d t) (glue X (a.trans b) d (glue X a b x y) z) =
      glue X (a.trans b) d (glue X a b x (underlying t y)) z := by
  rw [Diagram.extend, glue_append, glue_prepend]

end CatLib.BimodulePowers
