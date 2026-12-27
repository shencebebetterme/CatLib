/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:27:10 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonRecovery
public import CatLib.HopfAlgebra.Quantum.RibbonEquations
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # Isomorphism classes of ribbon elements

In EGNO 8.11.2, fixing (H,R) leaves the automorphisms of H preserving R.
Bialgebra isomorphisms between Hopf algebras automatically preserve the
antipode. We take the quotient by this action on ribbon elements.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)

/-- A quasitriangular Hopf automorphism carries the first ribbon element to the second. -/
def RibbonIsomorphic (r s : q.RibbonElement) : Prop :=
  ∃ e : H ≃ₐc[k] H, q.MapsR q e ∧ e r.v.val = s.v.val

/-- The orbit relation is equality after transport in the ribbon family. -/
theorem ribbonIsomorphic_iff_map (r s : q.RibbonElement) :
    q.RibbonIsomorphic r s ↔ ∃ (e : H ≃ₐc[k] H) (h : MapsR q q e), r.map h = s := by
  constructor
  · rintro ⟨e, h, w⟩
    exact ⟨e, h, RibbonElement.ext_val w⟩
  · rintro ⟨e, h, rfl⟩
    exact ⟨e, h, rfl⟩

theorem ribbonIsomorphic_equivalence : Equivalence q.RibbonIsomorphic where
  refl r := ⟨BialgEquiv.refl k H, MapsR.refl q, rfl⟩
  symm := by
    rintro r s ⟨e, h, j⟩
    exact ⟨e.symm, h.symm, by rw [← j, e.symm_apply_apply]⟩
  trans := by
    rintro r s t ⟨e, h, j⟩ ⟨f, h', j'⟩
    exact ⟨e.trans f, h.trans h', (congrArg f j).trans j'⟩

def ribbonSetoid : Setoid q.RibbonElement :=
  ⟨q.RibbonIsomorphic, q.ribbonIsomorphic_equivalence⟩

/-- Ribbon elements modulo R-preserving Hopf algebra automorphisms. -/
abbrev RibbonClasses := Quotient q.ribbonSetoid

end CatLib.QuasitriangularStructure
