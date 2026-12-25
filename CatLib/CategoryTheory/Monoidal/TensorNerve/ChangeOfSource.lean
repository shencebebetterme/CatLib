/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:58:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Tuples
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Image
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Monoidal equivalences induce equivalences on all tensor strings

Splitting off the first letter reduces the nonempty case to the product
of the original equivalence with the equivalence on the tail.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]

open Diagram

variable (G : C ⥤ D) [G.Monoidal]

/-- Applying a strong monoidal functor to a string is an equivalence
whenever its underlying functor is an equivalence. -/
theorem strings_equivalence [G.IsEquivalence] (n : ℕ) :
    (Diagram.map G (Fin (n+1))).IsEquivalence := by
  induction n with
  | zero =>
    let e : (Fin 0 → C) ≌ (Fin 0 → D) :=
      CategoryTheory.Equivalence.mk ((CategoryTheory.Functor.const _).obj Fin.elim0)
        ((CategoryTheory.Functor.const _).obj Fin.elim0)
        (NatIso.pi' fun i => Fin.elim0 i) (NatIso.pi' fun i => Fin.elim0 i)
    have p : (Diagram.map G (Fin (0+1)) ⋙ (emptyEquivalence D).inverse).IsEquivalence :=
      ((emptyEquivalence C).symm.trans e).isEquivalence_functor
    exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (emptyEquivalence D).inverse
  | succ n ih =>
    let e := G.asEquivalence.prod (Diagram.map G (Fin (n+1))).asEquivalence
    have p : (Diagram.map G (Fin (n+2)) ⋙ (step D n).inverse).IsEquivalence :=
      ((step C n).symm.trans e).isEquivalence_functor
    exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (step D n).inverse

/-- The equivalence on strings acts by applying the functor on every interval. -/
def mapStrings [G.IsEquivalence] (n : ℕ) : Strings C n ≌ Strings D n :=
  letI := strings_equivalence G n
  (Diagram.map G _).asEquivalence

end CatLib.TensorNerve
