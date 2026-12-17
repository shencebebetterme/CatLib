/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:21:14 +08:00
-/
import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! Regression tests for the shared ambient data of tensor and fusion categories. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib

noncomputable section

universe w w' v u

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [F : FusionCategory k C]

example : Abelian C := inferInstance
example : Linear k C := inferInstance
example : MonoidalCategory C := inferInstance
example : RigidCategory C := inferInstance
example : MonoidalPreadditive C := inferInstance
example : MonoidalLinear k C := inferInstance
example : FiniteAbelianCategory k C := inferInstance
example : FiniteTensorCategory k C := inferInstance
example : MultifusionCategory k C := inferInstance
example : IsFusionCategory k C := inferInstance
example : k ≃ₐ[k] End (𝟙_ C) := TensorCategory.unitEndEquiv (C := C) (k := k)

example : F.toMultifusionCategory.toFiniteMultitensorCategory.toMultitensorCategory =
    F.toFiniteTensorCategory.toTensorCategory.toMultitensorCategory := rfl

example : F.toMultifusionCategory.toFiniteMultitensorCategory =
    F.toFiniteTensorCategory.toFiniteMultitensorCategory := rfl

example : FusionCategory.ofExisting k C = F := rfl

end

section

variable (k : Type w) [Field k] (K : Type w') [Field K] (C : Type u) [Category.{v} C]
  [a : Abelian C] [Linear k C] [Linear K C] [m : MonoidalCategory C] [r : RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C] [IsFusionCategory K C]

-- Each scalar action packages with exactly the same chosen tensor product and duals.
example : (FusionCategory.ofExisting k C).abelian = a := rfl
example : (FusionCategory.ofExisting K C).monoidal = m := rfl
example : (FusionCategory.ofExisting k C).rigid = r := rfl
example : (FusionCategory.ofExisting k C).linear = (inferInstance : Linear k C) := rfl
example : (FusionCategory.ofExisting K C).linear = (inferInstance : Linear K C) := rfl

-- Both packages can be active at once when they select the same ambient structures.
example :
    let fk := FusionCategory.ofExisting k C
    let fK := FusionCategory.ofExisting K C
    letI : FusionCategory k C := fk
    letI : FusionCategory K C := fK
    (inferInstance : FusionCategory k C).monoidal = (inferInstance : FusionCategory K C).monoidal ∧
      (inferInstance : FusionCategory k C).rigid = (inferInstance : FusionCategory K C).rigid :=
  ⟨rfl, rfl⟩

end

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C]

example [FiniteTensorCategory k C] : FiniteAbelianCategory k C := inferInstance
example [FiniteTensorCategory k C] : IsTensorCategory k C := inferInstance
example [MultifusionCategory k C] (X : C) : IsFiniteSemisimple X :=
  IsMultifusionCategory.semisimple (k := k) X

end

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [s : MultitensorCategory k C] [Finite (SimpleClass C)] (hs : ∀ X : C, IsFiniteSemisimple X)

example : (MultifusionCategory.ofSemisimple k C hs).toMultitensorCategory = s := rfl

example (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    (FusionCategory.ofSemisimple k C hs hu).toMultitensorCategory = s := rfl

end

-- Searching for a colimit in an unrelated abelian category should finish at the usual budget.
example {D : Type*} [Category* D] [Abelian D] {X : D} (S : Subobject X) :
    HasColimit (parallelPair S.arrow 0) := inferInstance
