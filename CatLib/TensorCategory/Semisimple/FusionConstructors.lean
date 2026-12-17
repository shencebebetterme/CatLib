/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.FiniteTensor

/-! # Constructing fusion categories from semisimplicity

The identity of each simple object is its projective cover when every object is a finite
direct sum of simples. This gives constructors for §4.1 that take a semisimple decomposition
property and finite simple classes as inputs. -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u

section

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If all objects are finite sums of simples, each simple object `X` is projective.
Pulling an epimorphism back to `X` gives an epimorphism onto `X`. A nonzero simple
summand of the pullback provides a section and hence the desired lift. -/
theorem projective_simple_of_semisimple (semisimple : ∀ Y : C, IsFiniteSemisimple Y)
    (X : C) [Simple X] : Projective X where
  factors {E Y} f p _ := by
    have := (semisimple (pullback p f)).isSplitEpi (pullback.snd p f)
    refine ⟨section_ (pullback.snd p f) ≫ pullback.fst p f, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, IsSplitEpi.id, Category.id_comp]

end

section FixedAmbient

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

/-- A locally finite abelian category with finite simple classes and finite semisimple
decompositions is finite abelian. Its simple objects use their own identities as covers. -/
theorem FiniteAbelianCategory.ofSemisimple [LocallyFinite k C] [Finite (SimpleClass C)]
    (semisimple : ∀ X : C, IsFiniteSemisimple X) : FiniteAbelianCategory k C := by
  have covers (X : C) [Simple X] : ∃ (P : C) (p : P ⟶ X), IsProjectiveCover p :=
    ⟨X, 𝟙 X, projective_simple_of_semisimple semisimple X, inferInstance,
      fun q _ epi ↦ ⟨q, epi, by simp⟩⟩
  exact { ‹LocallyFinite k C› with
    exists_cover := covers
    presentation := fun X ↦ presentationOfSimpleCovers covers (LocallyFinite.finite_length (k := k) X)
    finite_simples := inferInstance }

/-- A finite index type for the classes of simple objects. Introduce it locally with
`letI := SimpleClass.fintype k C` when forming fusion matrices or summing over simples. -/
@[instance_reducible] noncomputable def SimpleClass.fintype [FiniteAbelianCategory k C] : Fintype (SimpleClass C) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact Fintype.ofFinite _

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsMultitensorCategory k C] [Finite (SimpleClass C)]

/-- A multitensor category with finitely many simple classes is multifusion when every
object has a finite semisimple decomposition. -/
theorem IsMultifusionCategory.ofSemisimple (semisimple : ∀ X : C, IsFiniteSemisimple X) :
    IsMultifusionCategory k C :=
  { FiniteAbelianCategory.ofSemisimple k C semisimple, ‹IsMultitensorCategory k C› with
    semisimple := semisimple }

/-- Scalar endomorphisms of the tensor unit upgrade the semisimple multitensor
category to a fusion category over `k`. -/
theorem IsFusionCategory.ofSemisimple (semisimple : ∀ X : C, IsFiniteSemisimple X)
    (unit_scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))) : IsFusionCategory k C :=
  { IsMultifusionCategory.ofSemisimple k C semisimple with unit_scalars := unit_scalars }

end FixedAmbient

section Structures

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C]
  [MultitensorCategory k C] [Finite (SimpleClass C)]

/-- A semisimple multitensor category with finitely many simple classes is multifusion.
Its underlying tensor product and duals are those of the given multitensor category. -/
abbrev MultifusionCategory.ofSemisimple (semisimple : ∀ X : C, IsFiniteSemisimple X) :
    MultifusionCategory k C :=
  letI := IsMultifusionCategory.ofSemisimple k C semisimple
  MultifusionCategory.ofExisting k C

/-- Equip a semisimple multitensor category with finitely many simple classes and scalar
unit endomorphisms with its fusion structure (EGNO §4.1). -/
abbrev FusionCategory.ofSemisimple (semisimple : ∀ X : C, IsFiniteSemisimple X)
    (unit_scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))) : FusionCategory k C :=
  letI := IsFusionCategory.ofSemisimple k C semisimple unit_scalars
  FusionCategory.ofExisting k C

end Structures

end CatLib
