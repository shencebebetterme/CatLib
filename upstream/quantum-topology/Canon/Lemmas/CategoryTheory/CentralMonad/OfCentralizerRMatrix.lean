/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The R-matrix of a centralizer in terms of conjugation coends.
-/
public import Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix
public import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer

@[expose] public section
/-!
# The R-matrix of a centralizer as that of conjugation coends

* `CategoryTheory.Centralizer.Structure.rMatrix_eq`: the R-matrix of every structure is that of
  the conjugation coends.
-/

open CategoryTheory MonoidalCategory CentralMonad

universe v u

namespace CategoryTheory.Centralizer.Structure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
variable {Z : Centralizer C} (s : Z.Structure)

/-- The R-matrix of every structure is that of the conjugation coends. -/
theorem rMatrix_eq (X Y : C) :
    s.rMatrix X Y = (Z.conjCoend X).u Y ≫ (Z.conjCoend Y).ι ▷ (Z.conjCoend X).T :=
  (Z.rMatrix_aux X Y (s.η.app Y)).trans (by rw [η_app])

end CategoryTheory.Centralizer.Structure
