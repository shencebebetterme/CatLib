/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
/-
Locally finite and finite linear abelian categories are invariant under linear equivalences.
-/
public import CatLib.TensorCategory.Equivalence.Basic
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section
open CatLib
/-! # Linear equivalences preserve local finiteness and finiteness -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

section Abelian

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- If the preadditive structure of a category is that of an abelian category, then the
preadditive structure of every equivalent category is that of an abelian category too. -/
theorem exists_abelian_of_equivalence (e : C ≌ D)
    (h : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›) :
    ∃ a : Abelian D, a.toPreadditive = ‹Preadditive D› := by
  obtain ⟨a, ha⟩ := h
  subst ha
  have : HasFiniteProducts D :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  exact ⟨abelianOfEquivalence e.inverse, rfl⟩

end Abelian

section Linear

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A linear equivalence carries finite-dimensional morphism spaces to finite-dimensional
morphism spaces. -/
theorem finite_hom_of_equivalence (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    (h : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (X Y : D) : Module.Finite k (X ⟶ Y) := by
  have := h (e.inverse.obj X) (e.inverse.obj Y)
  have h1 : Module.Finite k (e.functor.obj (e.inverse.obj X) ⟶ e.functor.obj (e.inverse.obj Y)) :=
    Module.Finite.of_surjective (e.functor.mapLinearMap k) (fun f => e.functor.map_surjective f)
  exact Module.Finite.equiv (M := e.functor.obj (e.inverse.obj X) ⟶ e.functor.obj (e.inverse.obj Y))
    (Linear.homCongr k (e.counitIso.app X) (e.counitIso.app Y))

/-- A category equivalent to a locally finite category by a linear functor is locally
finite. -/
theorem _root_.CatLib.AdmitsLocallyFinite.of_equivalence (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    [AdmitsLocallyFinite k C] : AdmitsLocallyFinite k D where
  abelian := exists_abelian_of_equivalence e (AdmitsLocallyFinite.abelian (k := k))
  laws :=
    letI := abelianOfPreadditive _ (exists_abelian_of_equivalence e (AdmitsLocallyFinite.abelian (k := k)))
    { hom_finite := finite_hom_of_equivalence k e AdmitsLocallyFinite.finite_hom
      finite_length := fun Y =>
        (AdmitsLocallyFinite.hasFiniteLength (k := k) (e.inverse.obj Y)).of_map_iso e.functor
          (e.counitIso.app Y) }

end Linear

section Finite

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- A category equivalent to a finite linear abelian category by a linear functor is a
finite linear abelian category. -/
theorem _root_.CatLib.AdmitsFiniteAbelian.of_equivalence (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    [AdmitsFiniteAbelian k C] : AdmitsFiniteAbelian k D :=
  letI := AdmitsLocallyFinite.toAbelian k C
  letI := AdmitsFiniteAbelian.laws (k := k) (C := C)
  letI := abelianOfPreadditive _ (exists_abelian_of_equivalence e ⟨inferInstance, rfl⟩)
  letI : e.symm.functor.Linear k := Equivalence.inverseLinear (R := k) e
  letI := FiniteAbelianCategory.ofLinearEquivalence k e.symm
  AdmitsFiniteAbelian.ofExisting k

/-- Linearly equivalent categories are finite linear abelian categories together. -/
theorem isFiniteAbelian_congr (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] :
    AdmitsFiniteAbelian k C ↔ AdmitsFiniteAbelian k D :=
  haveI : e.symm.functor.Additive := e.inverse_additive
  haveI : e.symm.functor.Linear k := Equivalence.inverseLinear (R := k) e
  ⟨fun _ => AdmitsFiniteAbelian.of_equivalence k e, fun _ => AdmitsFiniteAbelian.of_equivalence k e.symm⟩

end Finite

end CatLib.TensorCategory
