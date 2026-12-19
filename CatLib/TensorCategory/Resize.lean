/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:33:16 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.CategoryTheory.Linear.Transfer
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.CategoryTheory.Abelian.Transfer

/-! # Resizing the hom spaces of a finite tensor category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteTensorCategory
open CategoryTheory Limits MonoidalCategory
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
  let F := e.functor
  let a : End (𝟙_ C) ≃ₐ[k] End (F.obj (𝟙_ C)) := {
    __ := e.fullyFaithfulFunctor.mulEquivEnd (𝟙_ C)
    map_add' f g := End.ext (F.map_add (f := f.asHom) (g := g.asHom))
    commutes' r := by
      apply End.ext
      change F.map (r • 𝟙 (𝟙_ C)) = r • 𝟙 (F.obj (𝟙_ C))
      rw [F.map_smul,F.map_id] }
  let b := a.trans (endAlgEquivOfIso k (Functor.Monoidal.εIso F).symm)
  have eq : Function.Bijective (algebraMap k (End (𝟙_ C))) := by
    have h := b.symm.bijective.comp (IsTensorCategory.unit_scalars (k := k) (C := D))
    rwa [show b.symm ∘ algebraMap k (End (𝟙_ D)) =
      algebraMap k (End (𝟙_ C)) from funext b.symm.commutes] at h
  letI : IsTensorCategory k C := { unit_scalars := eq }
  exact FiniteTensorCategory.ofExisting k C

/-- Transport along an arbitrary change of category, with a linear
strong monoidal equivalence back to the original category. -/
theorem model (A : Type u) [Category.{v} A] (t : D ≌ A) :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : FiniteTensorCategory k B)
      (r : B ≌ D), r.functor.Additive ∧ r.functor.Linear k ∧ Nonempty r.functor.Monoidal := by
  let r := Monoidal.equivalenceTransported t
  let := Preadditive.ofFullyFaithful r.fullyFaithfulInverse
  let := r.fullyFaithfulInverse.additive_ofFullyFaithful
  let := linearOfFullyFaithful k r.inverse r.fullyFaithfulInverse
  let := linearFunctor_ofFullyFaithful k r.inverse r.fullyFaithfulInverse
  let : r.symm.functor.Additive := ‹r.inverse.Additive›
  let : r.symm.functor.Linear k := ‹r.inverse.Linear k›
  let : r.symm.functor.Monoidal := inferInstanceAs r.inverse.Monoidal
  let := ofMonoidalEquivalence k r.symm
  exact ⟨_,inferInstance,inferInstance,r.symm,inferInstance,inferInstance,⟨inferInstance⟩⟩

theorem resize (D : Type u) [Category* D] [FiniteTensorCategory k D] [LocallySmall.{v} D] :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : FiniteTensorCategory k B)
      (r : B ≌ D), r.functor.Additive ∧ r.functor.Linear k ∧ Nonempty r.functor.Monoidal :=
  model k _ (ShrinkHoms.equivalence.{v} D)
end CatLib.FiniteTensorCategory
