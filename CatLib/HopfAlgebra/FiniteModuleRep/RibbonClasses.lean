/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:32:20 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonComparison

/-! # Classification of ribbon structures over a fixed fiber functor

EGNO Proposition 8.11.2 with the authors’ p. 221 correction and the
fiber-preserving equivalence convention of 5.2.3. Algebraic isomorphism
is defined by R-preserving automorphisms. Categorical equivalence is
defined independently, using braided tensor equivalences respecting the
twists with a monoidal identification of the forgetful functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
variable [FiniteDimensional k H]

theorem ribbonFiberEquivalent_equivalence : Equivalence q.RibbonFiberEquivalent where
  refl x := by
    obtain ⟨r, rfl⟩ := q.ribbonElementEquiv.surjective x
    exact (q.ribbonFiberEquivalent_iff r r).mpr (q.ribbonIsomorphic_equivalence.refl r)
  symm := by
    intro x y h
    obtain ⟨r, rfl⟩ := q.ribbonElementEquiv.surjective x
    obtain ⟨s, rfl⟩ := q.ribbonElementEquiv.surjective y
    exact (q.ribbonFiberEquivalent_iff s r).mpr
      (q.ribbonIsomorphic_equivalence.symm ((q.ribbonFiberEquivalent_iff r s).mp h))
  trans := by
    intro x y z h j
    obtain ⟨r, rfl⟩ := q.ribbonElementEquiv.surjective x
    obtain ⟨s, rfl⟩ := q.ribbonElementEquiv.surjective y
    obtain ⟨t, rfl⟩ := q.ribbonElementEquiv.surjective z
    exact (q.ribbonFiberEquivalent_iff r t).mpr
      (q.ribbonIsomorphic_equivalence.trans ((q.ribbonFiberEquivalent_iff r s).mp h)
        ((q.ribbonFiberEquivalent_iff s t).mp j))

def ribbonFiberSetoid : Setoid q.RepRibbon :=
  ⟨q.RibbonFiberEquivalent, q.ribbonFiberEquivalent_equivalence⟩

/-- Ribbon structures up to braided tensor equivalence over the forgetful functor. -/
abbrev RibbonFiberClasses := Quotient q.ribbonFiberSetoid

/-- For a finite-dimensional H the corrected assignment v ↦ θ = v⁻¹ on
finite-dimensional representations is a bijection on these classes. -/
def ribbonClassEquiv : q.RibbonClasses ≃ q.RibbonFiberClasses :=
  Quotient.congr q.ribbonElementEquiv fun r s => (q.ribbonFiberEquivalent_iff r s).symm

@[simp] theorem ribbonClassEquiv_mk (r : q.RibbonElement) :
    q.ribbonClassEquiv (Quotient.mk q.ribbonSetoid r) =
      Quotient.mk q.ribbonFiberSetoid r.toRibbonStructure := rfl

end CatLib.QuasitriangularStructure
