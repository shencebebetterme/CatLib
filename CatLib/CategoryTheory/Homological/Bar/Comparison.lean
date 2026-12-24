/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:23:49 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.RelativeLift

/-! # The relative comparison theorem, existence

Resolve the target and lift one square at a time. This works for
any pair of relative projective resolutions, including a non-bar
resolution in either variable.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

namespace Resolves
variable (hP : P.Resolves U) (hQ : Q.Resolves U) (m : ℕ)
  (g : P.obj (m+1) ⟶ Q.obj 0) (hg : P.d (m+1) ≫ g = 0)

include hP hQ hg

/-- At each step retain the equation needed to lift once more. -/
def liftAux : (n : ℕ) →
    {a : P.obj (m+n+1) ⟶ Q.obj (n+1) // P.d (m+n+1) ≫ a ≫ Q.d n = 0}
  | 0 =>
    let e := hQ.first (hP.projective m) g
    ⟨e.choose, by rw [e.choose_spec]; exact hg⟩
  | n+1 =>
    let a := liftAux n
    let e := hQ.next (hP.projective (m+n+1)) n (P.d (m+n+1) ≫ a.val)
      (by rw [assoc]; exact a.property)
    ⟨e.choose, by erw [e.choose_spec, ← assoc, P.square (m+n+1), zero_comp]⟩

/-- Fill equation (19) with a fixed choice of arrows. -/
def lifting : P.Lifting Q m g where
  map n := (liftAux hP hQ m g hg n).val
  start := (hQ.first (hP.projective m) g).choose_spec
  step n := (hQ.next (hP.projective (m+n+1)) n
    (P.d (m+n+1) ≫ (liftAux hP hQ m g hg n).val)
    (by rw [assoc]; exact (liftAux hP hQ m g hg n).property)).choose_spec.symm

end Resolves

end CatLib.Augmented
