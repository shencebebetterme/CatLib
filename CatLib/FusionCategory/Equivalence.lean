/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:32 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Transport of a fusion structure along a linear tensor equivalence

The source keeps its original tensor product, addition and scalar action.
The equivalence supplies duals, finite simple classes, semisimplicity and the
identification of the unit endomorphisms with the ground field.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib

variable (k : Type*) [Field k]
variable {C D : Type*} [Category* C] [Category* D]

section Abelian

variable [Abelian C] [Abelian D] (e : C ≌ D) [e.functor.Additive]
include e
attribute [local instance] Abelian.hasFiniteBiproducts

/-- An additive equivalence preserves finite semisimple decompositions. -/
theorem isFiniteSemisimple_of_equivalence (h : ∀ Y : D, IsFiniteSemisimple Y) (X : C) :
    IsFiniteSemisimple X := by
  obtain ⟨n, V, hV, ⟨a⟩⟩ := h (e.functor.obj X)
  let (i : Fin n) : Simple (V i) := hV i
  refine ⟨n, e.inverse.obj ∘ V, fun i => simple_obj e.inverse (V i), ?_⟩
  exact ⟨e.unitIso.app X ≪≫ e.inverse.mapIso a ≪≫ e.inverse.mapBiproduct V⟩

end Abelian

variable [Preadditive C] [Linear k C] [MonoidalCategory C]
variable [Abelian D] [Linear k D] [MonoidalCategory D]
variable [RigidCategory D] [MonoidalPreadditive D]
variable (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k] [e.functor.Monoidal]

section Multifusion
variable [IsMultifusionCategory k D]

/-- Pull back the multifusion laws to a category with its given abelian
and rigid structures. This avoids replacing any of the chosen instances
when the equivalence comes from an induced or transported category. -/
theorem IsMultifusionCategory.ofMonoidalEquivalence
    {A : Type*} [Category* A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [RigidCategory A] (f : A ≌ D)
    [f.functor.Additive] [f.functor.Linear k] [f.functor.Monoidal] :
    IsMultifusionCategory k A := by
  have ss := isFiniteSemisimple_of_equivalence f (IsMultifusionCategory.semisimple (k := k) (C := D))
  let : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := k)
  let : Finite (SimpleClass A) := Finite.of_equiv (SimpleClass D) (SimpleClass.equivOfEquivalence f).symm
  let : LocallyFinite k A :=
    { hom_finite := fun X Y => FiniteDimensional.of_injective
        (f.functor.mapLinearMap k) f.functor.map_injective
      finite_length := fun X => (ss X).hasFiniteLength }
  let : MonoidalLinear k A := MonoidalLinear.ofFaithful k f.functor
  let : IsMultitensorCategory k A := {}
  exact IsMultifusionCategory.ofSemisimple k A ss

/-- Transport all the multifusion structure, keeping the tensor and linear
structures already chosen on the source. -/
@[instance_reducible] def MultifusionCategory.ofMonoidalEquivalence : MultifusionCategory k C := by
  letI : HasFiniteProducts C := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI := abelianOfEquivalence e.functor
  letI := rigidCategoryOfEquivalence e.toAdjunction
  letI := monoidalPreadditive_of_faithful e.functor
  letI := IsMultifusionCategory.ofMonoidalEquivalence k e
  exact MultifusionCategory.ofExisting k C

end Multifusion

variable [IsFusionCategory k D]

include e in
omit [e.functor.Additive] in
/-- A linear tensor equivalence identifies the scalar actions on the tensor units. -/
theorem unit_scalars_of_equivalence :
    Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  let F := e.functor
  let u := Functor.Monoidal.εIso F
  let T (a : End (𝟙_ C)) : End (𝟙_ D) := .of (u.hom ≫ F.map a.asHom ≫ u.inv)
  have inj : Function.Injective T := by
    intro f g h
    apply End.ext
    exact F.map_injective ((cancel_mono u.inv).mp ((cancel_epi u.hom).mp (congrArg End.asHom h)))
  have scalar (r : k) : T (algebraMap k _ r) = algebraMap k _ r := by
    apply End.ext
    change u.hom ≫ F.map (r • 𝟙 _) ≫ u.inv = r • 𝟙 _
    simp [Linear.comp_smul, Linear.smul_comp]
  have bij := IsTensorCategory.unit_scalars (k := k) (C := D)
  constructor
  · intro r s h
    apply bij.injective
    exact (scalar r).symm.trans ((congrArg T h).trans (scalar s))
  · intro f
    obtain ⟨r, hr⟩ := bij.surjective (T f)
    exact ⟨r, inj ((scalar r).trans hr)⟩

/-- Pull back the fusion laws to a category with its given abelian
and rigid structures. This avoids replacing any of the chosen instances
when the equivalence comes from an induced or transported category. -/
theorem IsFusionCategory.ofMonoidalEquivalence
    {A : Type*} [Category* A] [Abelian A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [RigidCategory A] (f : A ≌ D)
    [f.functor.Additive] [f.functor.Linear k] [f.functor.Monoidal] :
    IsFusionCategory k A := by
  exact { IsMultifusionCategory.ofMonoidalEquivalence k f with
    unit_scalars := unit_scalars_of_equivalence k f }

/-- A complex-linear or field-linear strong monoidal equivalence pulls a fusion
structure back to the given tensor product on its source. -/
@[instance_reducible] def FusionCategory.ofMonoidalEquivalence : FusionCategory k C := by
  letI : HasFiniteProducts C := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  letI := abelianOfEquivalence e.functor
  letI := rigidCategoryOfEquivalence e.toAdjunction
  letI := monoidalPreadditive_of_faithful e.functor
  letI := IsFusionCategory.ofMonoidalEquivalence k e
  exact FusionCategory.ofExisting k C

end CatLib
