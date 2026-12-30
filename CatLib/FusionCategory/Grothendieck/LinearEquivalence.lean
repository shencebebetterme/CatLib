/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:46:47 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.LinearLabels
public import CatLib.CategoryTheory.Semisimple.SimpleClasses
public import CatLib.TensorCategory.FiniteTensor

/-! # Matching the simple labels of multifusion categories

Only the linear categories are matched. The source and target can have
different object and morphism universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.SimpleClass
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k]

/-- Every bijection of simple classes lifts to a linear equivalence.
It need not preserve the monoidal structures. -/
theorem exists_linearEquivalence {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] (e : SimpleClass C ≃ SimpleClass D) :
    ∃ E : C ≌ D, E.functor.Linear k ∧ equivOfEquivalence E = e := by
  have := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  obtain ⟨E,l,⟨m⟩⟩ := linear_of_numberings (Equiv.refl _) e (split_of_isAlgClosed C k)
    (split_of_isAlgClosed D k) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k))
  exact ⟨E,l,Equiv.ext fun i => eq_of_iso (mapRepIso E.functor i ≪≫ (m i).symm)⟩

end CatLib.SimpleClass
