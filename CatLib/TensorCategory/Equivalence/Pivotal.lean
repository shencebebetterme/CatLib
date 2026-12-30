/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:20:47 +08:00
-/
module

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:28:53 +08:00
-/

public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.Pivotal.Cover.Universal
public import CatLib.TensorCategory.Pivotal.Restriction

/-! # Pivotal compatibility of tensor equivalences

A pivot on the target restricts along any tensor equivalence. When the
source admits at most one pivot this restriction agrees with its given
pivot, without any corresponding uniqueness assumption on the target.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- A linear tensor equivalence identifying the two pivotal structures. -/
def PivotallyEquivalent (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (p : PivotalStructure C) (q : PivotalStructure D) : Prop :=
  ∃ e : C ≌ D, e.functor.Linear k ∧ ∃ _ : e.functor.Monoidal, PivotalPair.Preserves e.functor p q

theorem pivotallyEquivalent_of_unique {k : Type*} [Field k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (p : PivotalStructure C) (q : PivotalStructure D) [Subsingleton (PivotalStructure C)]
    (e : C ≌ D) (lin : e.functor.Linear k) [e.functor.Monoidal] :
    PivotallyEquivalent k p q := by
  refine ⟨e,lin,inferInstance,?_⟩
  rw [Subsingleton.elim p (q.restrict e.functor)]
  exact q.restrict_component e.functor

variable {k : Type*} [Field k]
  {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]

theorem PivotallyEquivalent.tensor {p : PivotalStructure C} {q : PivotalStructure D}
    (e : PivotallyEquivalent k p q) : TensorCategory.IsTensorEquivalent k C D := by
  obtain ⟨E,l,m,_⟩ := e
  exact (TensorCategory.isTensorEquivalent_iff k C D).mpr
    ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩

/-- If the source pivot is unique, forgetting the pivot preserves and
reflects equivalence. -/
theorem PivotallyEquivalent.iff_tensor_of_unique (k : Type*) [Field k]
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]
    (p : PivotalStructure C) (q : PivotalStructure D) (unique : Subsingleton (PivotalStructure C)) :
    PivotallyEquivalent k p q ↔ TensorCategory.IsTensorEquivalent k C D := by
  refine ⟨fun t => t.tensor,fun t => ?_⟩
  obtain ⟨E,m,_,l⟩ := (TensorCategory.isTensorEquivalent_iff k C D).mp t
  exact pivotallyEquivalent_of_unique p q E l

end CatLib
