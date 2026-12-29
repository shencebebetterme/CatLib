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

The chosen model has its Hom spaces in the universe of the ground field.
Transporting the tensor structure leaves the underlying equivalence linear.
-/

@[expose] public section
noncomputable section
open scoped CatLib.LinearTransport
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts uliftCategory
set_option backward.isDefEq.respectTransparency false
universe v u
variable (k : Type u) [Field k]

/-- Finite lists of simple representatives parametrize the objects up to
isomorphism, and each Hom is equivalent to a finite power of k. -/
theorem MultifusionCategory.essentiallySmall (C : Type*) [Category* C] [MultifusionCategory k C] :
    EssentiallySmall.{u} C := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let obj (a : Σ n : ℕ, Fin n → SimpleClass C) : Skeleton C :=
    toSkeleton (⨁ fun j => (a.2 j).rep)
  refine (essentiallySmall_iff C).mpr ⟨small_of_surjective (f := obj) ?_,
    ⟨fun x y => ⟨_, ⟨(Module.finBasis k (x ⟶ y)).equivFun.toEquiv⟩⟩⟩⟩
  intro X
  obtain ⟨n, V, ⟨iso⟩⟩ :=
    (IsMultifusionCategory.semisimple (k := k) ((fromSkeleton C).obj X)).exists_rep_decomposition
  exact ⟨⟨n, V⟩, toSkeleton_eq_iff.mpr ⟨iso.symm⟩⟩

/-- Choose the object universe of a multifusion model independently of the
universes of the original category. Its morphisms live in the ground field universe. -/
theorem MultifusionCategory.exists_model_in (C : Type*) [Category* C] [MultifusionCategory k C] :
    ∃ (D : Type (max v u)) (_ : Category.{u} D) (_ : MultifusionCategory k D) (e : C ≌ D),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let := MultifusionCategory.essentiallySmall k C
  let E : C ≌ ULift.{v} (SmallModel.{u} C) := (equivSmallModel C).trans ULift.equivalence
  let e := Monoidal.equivalenceTransported E
  let := MultifusionCategory.ofMonoidalEquivalence k e.symm
  exact ⟨_, inferInstance, inferInstance, e, inferInstance, ⟨inferInstance⟩⟩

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
  let := MultifusionCategory.essentiallySmall k C
  let E : C ≌ ULift.{v} (SmallModel.{u} C) := (equivSmallModel C).trans ULift.equivalence
  let e := Monoidal.equivalenceTransported E
  let := FusionCategory.ofMonoidalEquivalence k e.symm
  exact ⟨_, inferInstance, inferInstance, e, inferInstance, ⟨inferInstance⟩⟩

/-- Transport the fusion structure to a linear tensor model in the universes
of CatLib's matrix Deligne product. -/
theorem FusionCategory.exists_standard_model (C : Type*) [Category* C] [FusionCategory k C] :
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FusionCategory k D) (e : C ≌ D),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  FusionCategory.exists_model_in.{u+1} k C

end CatLib
