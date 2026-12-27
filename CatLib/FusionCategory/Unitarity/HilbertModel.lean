/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:55:44 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.FullyFaithful
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.FusionCategory.Resize
public import CatLib.Models.GradedHilbert.CStarCategory

/-! # A C*-structure on the underlying category of a complex fusion category

Choosing orthonormal bases in the multiplicity spaces gives adjoints. This
uses no positivity of a pivotal structure and makes no assertion about
compatibility of the resulting dagger with the given tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

/-- Passing through a small linear model leaves both source universes free. -/
theorem exists_hilbert_model (C : Type*) [Category* C] [FusionCategory ℂ C] :
    ∃ (n : ℕ) (E : C ≌ GradedHilbert (Fin n)), E.functor.Additive ∧ E.functor.Linear ℂ := by
  obtain ⟨D, _, _, e, lin, _⟩ := FusionCategory.exists_standard_model ℂ C
  let := SimpleClass.fintype ℂ D
  let a := (Fintype.equivFin (SimpleClass D)).symm
  let g := SimpleClass.gradedEquivalence a (split_of_isAlgClosed D ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ))
  let : g.functor.Linear ℂ := inferInstanceAs ((SimpleClass.multiplicities a).Linear ℂ)
  let h := GradedHilbert.equivalence (I := Fin (Fintype.card (SimpleClass D)))
  let : h.functor.Linear ℂ := { map_smul := fun _ _ => rfl }
  refine ⟨_, (e.trans g).trans h.symm, ?_, ?_⟩
  · exact Functor.additive_of_preserves_binary_products _
  · exact inferInstanceAs (((e.functor ⋙ g.functor) ⋙ h.inverse).Linear ℂ)

/-- The underlying linear category of every complex fusion category admits a
C*-structure. The dagger generally depends on the chosen multiplicity bases. -/
theorem nonempty_cstar (C : Type*) [Category* C] [FusionCategory ℂ C] :
    Nonempty (CStarCategory C) := by
  obtain ⟨n, E, _, _⟩ := exists_hilbert_model C
  exact ⟨CStarCategory.ofFullyFaithful E.fullyFaithfulFunctor⟩

end CatLib.FusionCategory
