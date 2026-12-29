/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:33:16 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.CategoryTheory.Linear.MonoidalTransport
public import CatLib.TensorCategory.Semisimple.Faithful
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # Resizing the hom spaces of a finite tensor category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteTensorCategory
open CategoryTheory Limits MonoidalCategory
open scoped CatLib.LinearTransport
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe v u

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [FiniteTensorCategory k D]
    (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] [e.functor.Monoidal]

/-- Pull back a finite tensor category structure, preserving the given
linear and monoidal structures. -/
@[instance_reducible] def ofMonoidalEquivalence : FiniteTensorCategory k C := by
  letI : HasFiniteProducts C := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI := abelianOfEquivalence e.functor
  letI := rigidCategoryOfEquivalence e.toAdjunction
  letI := monoidalPreadditive_of_faithful e.functor
  letI := MonoidalLinear.ofFaithful k e.functor
  letI := FiniteAbelianCategory.ofLinearEquivalence k e
  letI : IsMultitensorCategory k C := {}
  letI : IsTensorCategory k C := { unit_scalars := unit_scalars_of_equivalence k e }
  exact FiniteTensorCategory.ofExisting k C

/-- Transport along an arbitrary change of category, with a linear
strong monoidal equivalence back to the original category. -/
theorem model (A : Type u) [Category.{v} A] (t : D ≌ A) :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : FiniteTensorCategory k B)
      (r : B ≌ D), r.functor.Additive ∧ r.functor.Linear k ∧ Nonempty r.functor.Monoidal := by
  let r := Monoidal.equivalenceTransported t
  let := ofMonoidalEquivalence k r.symm
  exact ⟨_,inferInstance,inferInstance,r.symm,inferInstance,inferInstance,⟨inferInstance⟩⟩

theorem resize (D : Type u) [Category* D] [FiniteTensorCategory k D] [LocallySmall.{v} D] :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : FiniteTensorCategory k B)
      (r : B ≌ D), r.functor.Additive ∧ r.functor.Linear k ∧ Nonempty r.functor.Monoidal :=
  model k _ (ShrinkHoms.equivalence.{v} D)
end CatLib.FiniteTensorCategory
