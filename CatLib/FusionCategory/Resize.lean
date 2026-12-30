/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:27:52 +08:00
-/
/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:04:29 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalTransport
public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.FusionCategory.Equivalence
public import Mathlib.CategoryTheory.EssentiallySmall

/-! # Small models of fusion and multifusion categories

The skeleton is small in every universe. Morphisms can be placed
in any universe containing a copy of the ground field.
Transporting the tensor structure leaves the underlying equivalence linear.
-/

@[expose] public section
noncomputable section
open scoped CatLib.LinearTransport
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v w u
variable (k : Type u) [Field k]

/-- Finite lists of simple representatives parametrize all objects up to
isomorphism, independently of the cardinality of the field. -/
theorem MultifusionCategory.small_skeleton (C : Type*) [Category* C] [MultifusionCategory k C] :
    Small.{v} (Skeleton C) := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let obj (a : Σ n : ℕ, Fin n → SimpleClass C) : Skeleton C :=
    toSkeleton (⨁ fun j => (a.2 j).rep)
  refine small_of_surjective (f := obj) ?_
  intro X
  obtain ⟨n, V, ⟨iso⟩⟩ :=
    (IsMultifusionCategory.semisimple (k := k) ((fromSkeleton C).obj X)).exists_rep_decomposition
  exact ⟨⟨n, V⟩, toSkeleton_eq_iff.mpr ⟨iso.symm⟩⟩

theorem MultifusionCategory.essentiallySmall (C : Type*) [Category* C] [MultifusionCategory k C] :
    EssentiallySmall.{u} C :=
  (essentiallySmall_iff C).mpr ⟨small_skeleton k C, LocallyFinite.locallySmall k C⟩

/-- Choose the universe of objects independently of the universe of
morphisms, provided only that the latter contains a copy of the field. -/
theorem MultifusionCategory.exists_model_of_small_field [Small.{w} k]
    (C : Type*) [Category* C] [MultifusionCategory k C] :
    ∃ (B : Type v) (_ : Category.{w} B) (_ : MultifusionCategory k B) (e : B ≌ C),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let := MultifusionCategory.small_skeleton.{v} k C
  let E := (skeletonEquivalence C).symm.trans (Shrink.equivalence.{v} (Skeleton C))
  let := (locallySmall_congr E).mp (LocallyFinite.locallySmall.{w} k C)
  let e := Monoidal.equivalenceTransported (E.trans (ShrinkHoms.equivalence.{w} _))
  let := MultifusionCategory.ofMonoidalEquivalence k e.symm
  exact ⟨_, inferInstance, inferInstance, e.symm, inferInstance, ⟨inferInstance⟩⟩

/-- Scalar endomorphisms of the unit are preserved by the chosen
multifusion model. -/
theorem FusionCategory.exists_model_of_small_field [Small.{w} k]
    (C : Type*) [Category* C] [FusionCategory k C] :
    ∃ (B : Type v) (_ : Category.{w} B) (_ : FusionCategory k B) (e : B ≌ C),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨B,c,b,e,l,⟨m⟩⟩ := MultifusionCategory.exists_model_of_small_field.{v,w} k C
  let := isFusion_of_faithful e.functor (IsTensorCategory.unit_scalars (k := k) (C := C))
  exact ⟨B, c, FusionCategory.ofExisting k B, e, l, ⟨m⟩⟩

/-- Choose the object universe of a multifusion model independently of the
universes of the original category. Its morphisms live in the ground field universe. -/
theorem MultifusionCategory.exists_model_in (C : Type*) [Category* C] [MultifusionCategory k C] :
    ∃ (D : Type (max v u)) (_ : Category.{u} D) (_ : MultifusionCategory k D) (e : C ≌ D),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨B,c,b,e,l,⟨m⟩⟩ := MultifusionCategory.exists_model_of_small_field.{max v u,u} k C
  exact ⟨B, c, b, e.symm, e.inverseLinear (R := k), ⟨e.inverseMonoidal⟩⟩

/-- Transport the multifusion structure to a linear tensor model in the universes
of CatLib's matrix Deligne product. -/
theorem MultifusionCategory.exists_standard_model (C : Type*) [Category* C] [MultifusionCategory k C] :
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : MultifusionCategory k D) (e : C ≌ D),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  MultifusionCategory.exists_model_in.{u+1} k C

/-- Choose the object universe of a fusion model independently of the
universes of the original category. Its morphisms live in the ground field universe. -/
theorem FusionCategory.exists_model_in (C : Type*) [Category* C] [FusionCategory k C] :
    ∃ (D : Type (max v u)) (_ : Category.{u} D) (_ : FusionCategory k D) (e : C ≌ D),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨B,c,b,e,l,⟨m⟩⟩ := FusionCategory.exists_model_of_small_field.{max v u,u} k C
  exact ⟨B, c, b, e.symm, e.inverseLinear (R := k), ⟨e.inverseMonoidal⟩⟩

/-- Transport the fusion structure to a linear tensor model in the universes
of CatLib's matrix Deligne product. -/
theorem FusionCategory.exists_standard_model (C : Type*) [Category* C] [FusionCategory k C] :
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FusionCategory k D) (e : C ≌ D),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  FusionCategory.exists_model_in.{u+1} k C

end CatLib
