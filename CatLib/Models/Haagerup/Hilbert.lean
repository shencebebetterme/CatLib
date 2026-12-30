/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:59:39 +08:00
-/
module

public import CatLib.Models.Haagerup.Category
public import CatLib.FusionCategory.FusionMultiplicity.Unitary
public import CatLib.Models.GradedHilbert.UnitaryFusion

/-! # A Hilbert realization of the six Haagerup lines

Conjugating the transparent solution exchanges its two non-real
coefficients. The supplied inverse recouplings therefore implement
the adjoint in the given bases, without a change of vertex gauge.
-/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory FusionMultiplicity
set_option backward.isDefEq.respectTransparency false

theorem symbol_star (a b c d x y : Label) :
    star (F a b c d x y) = G a b c d x y := by
  unfold F G symbol num
  cases entry a b c d x y <;>
    norm_num [Entry.num,Coeff.value,Coeff.realPart,Coeff.ground,Coeff.six,Complex.star_def]

/-- The original markings are retained by the equivalence to the
six-object recoupling model. -/
def hilbert : GradedHilbert.UnitaryModel Category :=
  Hilbert.ofOrthonormalRecoupling recoupling
    (fun a b c d p q => symbol_star a b c d p.1 q.1)

end CatLib.Haagerup
