/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 04:08:22 +08:00
-/
import CatLib.FusionCategory.GoodReduction.Valuation

/-! # Rigid valuation models and the two fibers -/

open CategoryTheory CatLib CatLib.FusionMultiplicity IsLocalRing

variable {k I M : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {p : ℕ}

example (V : ValuationSubring k) [CharP (ResidueField V) p] (Q : N.RigidForm V)
    (hp : p.Prime) : (Q.map V.subtype).CanSpecialize p :=
  (Rules.RigidForm.canSpecialize_iff_valuation _ hp).mpr ⟨V,inferInstance,Q,rfl⟩

example {C : Type*} [Category.{0} C] [FusionCategory k C]
    (h : HasRecouplingReduction k C p) (hp : p.Prime) :
    ∃ (P : RecouplingPresentation k C) (V : ValuationSubring k)
      (_ : CharP (ResidueField V) p) (Q : P.rules.RigidForm V),
      Q.map V.subtype = P.form ∧
        Nonempty (FusionCategory (ResidueField V) (Q.map (residue V)).Space) := by
  obtain ⟨P,V,ch,Q,e,_⟩ := h.valuation_fiber hp
  exact ⟨P,V,ch,Q,e,⟨(Q.map (residue V)).fusion⟩⟩

#print axioms nonunit_of_residue_map
#print axioms exists_valuation_of_nonunit
#print axioms Rules.RigidForm.canSpecialize_of_subring
#print axioms Rules.RigidForm.canSpecialize_iff_valuation
#print axioms hasRecouplingReduction_iff_valuation
#print axioms HasRecouplingReduction.valuation_fiber
