/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.Equivariant.FibreLift
public import CatLib.HigherCategory.Infinity.RightAnodyne

@[expose] public section
/-! # Lifts to a Kan fibration along weak homotopy equivalences -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {K K' E B X Y : SSet.{u}}

/-- A map that lifts against all monomorphisms is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_rlp {p : X ⟶ Y}
    (hp : ∀ {A A' : SSet.{u}} (i : A ⟶ A') [Mono i], HasLiftingProperty i p) :
    HigherCat.IsWeakEquivalence p := by
  obtain ⟨g, hg, ⟨H⟩⟩ :=
    InfinityCat.exists_section_of_hasLiftingProperty_boundary p fun n => hp _
  exact isWeakEquivalence_of_homotopyInverse p g (HomotopyClass.mk_eq_of_homotopy H)
    (congrArg HomotopyClass.mk hg)

end CobordismLow
