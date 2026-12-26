/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:27:52 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Transfer
public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.FusionCategory.Equivalence
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Small models of fusion categories

The chosen model has its Hom spaces in the universe of the ground field.
Transporting the tensor structure leaves the underlying equivalence linear.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts uliftCategory
set_option backward.isDefEq.respectTransparency false
universe u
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

/-- Transport the fusion structure to a linear tensor model in the universes
of CatLib's matrix Deligne product. -/
theorem FusionCategory.exists_standard_model (C : Type*) [Category* C] [FusionCategory k C] :
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FusionCategory k D) (e : C ≌ D),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let := MultifusionCategory.essentiallySmall k C
  let E : C ≌ ULift.{u+1} (SmallModel.{u} C) := (equivSmallModel C).trans ULift.equivalence
  let e := Monoidal.equivalenceTransported E
  let := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let := linearOfFullyFaithful k e.inverse e.fullyFaithfulInverse
  let := linearFunctor_ofFullyFaithful k e.inverse e.fullyFaithfulInverse
  let : e.symm.functor.Additive := ‹e.inverse.Additive›
  let : e.symm.functor.Linear k := ‹e.inverse.Linear k›
  let : e.functor.Linear k := Equivalence.inverseLinear (R := k) e.symm
  let : e.symm.functor.Monoidal := inferInstanceAs e.inverse.Monoidal
  let := FusionCategory.ofMonoidalEquivalence k e.symm
  exact ⟨_, inferInstance, inferInstance, e, inferInstance, ⟨inferInstance⟩⟩

end CatLib
