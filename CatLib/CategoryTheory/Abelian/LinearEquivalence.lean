/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:17:37 +08:00
-/
module

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:32 +08:00
-/

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:05:39 +08:00
-/

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms
public import CatLib.CategoryTheory.Linear.Transfer
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.EssentiallySmall

/-! # Splitness, semisimplicity and universes under linear equivalence

The transported linear model keeps the object universe. The new
morphism universe only needs to contain copies of the Hom spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe v u

variable {C D : Type*} [Category* C] [Category* D]


variable [Abelian C] [Abelian D] (e : C ≌ D) [e.functor.Additive]
include e in
/-- An additive equivalence preserves finite semisimple decompositions. -/
theorem isFiniteSemisimple_of_equivalence (h : ∀ Y : D, IsFiniteSemisimple Y) (X : C) :
    IsFiniteSemisimple X := by
  obtain ⟨n, V, hV, ⟨a⟩⟩ := h (e.functor.obj X)
  let (i : Fin n) : Simple (V i) := hV i
  refine ⟨n, e.inverse.obj ∘ V, fun i => simple_obj e.inverse (V i), ?_⟩
  exact ⟨e.unitIso.app X ≪≫ e.inverse.mapIso a ≪≫ e.inverse.mapBiproduct V⟩

variable {k : Type*} [Field k] [Linear k C] [Linear k D]

omit [e.functor.Additive] in
include e in
/-- A linear equivalence to a split category detects splitness. -/
theorem IsSplit.of_equivalence [e.functor.Linear k] (s : IsSplit k D) : IsSplit k C := by
  intro X h
  let := simple_obj e.functor X
  apply HasScalarEnd.bijective_algebraMap
  apply HasScalarEnd.of_exists_smul (id_nonzero X)
  intro f
  obtain ⟨a,r⟩ := (HasScalarEnd.of_bijective (s _)).exists_smul (e.functor.map f)
  exact ⟨a, e.functor.map_injective (by rw [Functor.map_smul, CategoryTheory.Functor.map_id, r])⟩

/-- A finite-dimensional vector space is small in the universe
of any copy of the ground field. -/
theorem LocallyFinite.locallySmall (k : Type*) [Field k] (A : Type*) [Category* A] [Abelian A]
    [Linear k A] [LocallyFinite k A] [Small.{v} k] : LocallySmall.{v} A :=
  ⟨fun x y => small_of_injective (Module.finBasis k (x ⟶ y)).equivFun.injective⟩

/-- Resize the Hom spaces of an abelian linear category. -/
theorem Linear.resize (k : Type*) [Field k] (A : Type u) [Category* A] [Abelian A]
    [Linear k A] [LocallySmall.{v} A] :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : Abelian B) (_ : Linear k B)
      (E : B ≌ A), E.functor.Linear k := by
  let E := (ShrinkHoms.equivalence.{v} A).symm
  let := Preadditive.ofFullyFaithful E.fullyFaithfulFunctor
  let := E.fullyFaithfulFunctor.additive_ofFullyFaithful
  let := linearOfFullyFaithful k E.functor E.fullyFaithfulFunctor
  let := linearFunctor_ofFullyFaithful k E.functor E.fullyFaithfulFunctor
  let : HasFiniteProducts (ShrinkHoms A) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  let := abelianOfEquivalence E.functor
  exact ⟨ShrinkHoms A,inferInstance,inferInstance,inferInstance,E,inferInstanceAs (E.functor.Linear k)⟩

end CatLib
