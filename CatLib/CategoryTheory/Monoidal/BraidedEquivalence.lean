/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:51:19 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Braided monoidal equivalences without enrichment

The braiding comparison is part of the functor data. The quasi-inverse
uses the right adjoint monoidal structure, so both the unit and counit
of the chosen equivalence are monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- A braided strong monoidal functor together with a chosen quasi-inverse. -/
structure BraidedEquivalence (C D : Type*) [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] where
  equiv : C ≌ D
  [braided : equiv.functor.Braided]

attribute [instance] BraidedEquivalence.braided

namespace BraidedEquivalence
variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory H]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory H]

/-- Use the specified quasi-inverse with the adjoint structure. -/
def symm (e : BraidedEquivalence C D) : BraidedEquivalence D C where
  equiv := e.equiv.symm
  braided := inverseBraided e.equiv

theorem isMonoidal (e : BraidedEquivalence C D) :
    letI : e.equiv.inverse.Braided := e.symm.braided
    e.equiv.IsMonoidal := by
  let := e.equiv.inverseMonoidal
  infer_instance

/-- Compose both the equivalences and their braid-preserving functors. -/
def trans (e : BraidedEquivalence C D) (f : BraidedEquivalence D H) :
    BraidedEquivalence C H where
  equiv := e.equiv.trans f.equiv
  braided := inferInstanceAs (e.equiv.functor ⋙ f.equiv.functor).Braided

end BraidedEquivalence
end CatLib
