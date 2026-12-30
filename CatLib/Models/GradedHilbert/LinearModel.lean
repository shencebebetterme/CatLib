/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:55:44 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.FullyFaithful
public import CatLib.CategoryTheory.Semisimple.LinearLabels
public import CatLib.Models.GradedHilbert.CStarCategory

/-! # Hilbert models of finite semisimple complex categories

The multiplicity spaces of simple objects give a linear equivalence
with a finite family of matrix blocks. Transport of the matrix adjoint
provides a C*-structure on the original category. No tensor product
is involved in either assertion.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [Abelian C] [Linear ℂ C]
    [LocallyFinite ℂ C] [Finite (SimpleClass C)] (ss : ∀ X : C, IsFiniteSemisimple X)

include ss

/-- The number of blocks is precisely the number of simple classes. -/
theorem exists_hilbert_model :
    ∃ E : C ≌ GradedHilbert (Fin (Nat.card (SimpleClass C))),
      E.functor.Additive ∧ E.functor.Linear ℂ := by
  let v := (Finite.equivFin (SimpleClass C)).symm
  obtain ⟨g, _, _⟩ := SimpleClass.exists_graded_equivalence v (split_of_isAlgClosed C ℂ) ss
  let h := GradedHilbert.equivalence (I := Fin (Nat.card (SimpleClass C)))
  let : h.functor.Linear ℂ := { map_smul := fun _ _ => rfl }
  exact ⟨g.trans h.symm, Functor.additive_of_preserves_binary_products _,
    inferInstanceAs ((g.functor ⋙ h.inverse).Linear ℂ)⟩

/-- The chosen C*-structure depends on the multiplicity bases. -/
theorem nonempty_cstar : Nonempty (CStarCategory C) := by
  obtain ⟨E, _, _⟩ := exists_hilbert_model C ss
  exact ⟨CStarCategory.ofFullyFaithful E.fullyFaithfulFunctor⟩

end CatLib.Semisimple
