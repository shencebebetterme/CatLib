/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Finite-dimensional vector spaces as a module category over graded vector spaces.
-/
public import Canon.Lemmas.Semisimple.Projective
public import Canon.Lemmas.SemisimpleAbelian.Fusion
public import Canon.Lemmas.TensorCat.DualNumberModules
public import Canon.Lemmas.TensorCat.VecG.DirectSum

@[expose] public section
/-! # Graded vector spaces act on vector spaces through the forgetful functor -/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe u v w

section Exact

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] {D : Type*} [Category D] [Abelian D] (F : C ⥤ D)
  [F.Additive]

include k in
/-- Every object of a locally finite semisimple category is projective for its abelian
structure, so an additive functor out of it sends short exact sequences to short exact
sequences; here, that it preserves finite limits. -/
theorem preservesFiniteLimits_of_isSemisimple : PreservesFiniteLimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact preservesFiniteLimits_of_forall_projective F fun X =>
    CategoryTheory.Semisimple.projective_of_isSemisimple
      (fun X => IsSemisimple.isSemisimpleObject X) X

include k in
/-- An additive functor out of a locally finite semisimple category preserves finite
colimits. -/
theorem preservesFiniteColimits_of_isSemisimple : PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact preservesFiniteColimits_of_forall_projective F fun X =>
    CategoryTheory.Semisimple.projective_of_isSemisimple
      (fun X => IsSemisimple.isSemisimpleObject X) X

end Exact

end TensorCat
