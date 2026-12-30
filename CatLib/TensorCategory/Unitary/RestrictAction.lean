/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:37:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Unitary.Action
public import CatLib.TensorCategory.Unitary.Functor

/-! # Pullback of dagger actions along unitary tensor functors -/

@[expose] public section
namespace CatLib.Unitary.Modules.DaggerAction
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  [DaggerCategory A] [DaggerCategory B]

/-- A unitary tensor comparison restricts the action with its original adjoints. -/
theorem restrict (M : Type*) [Category* M] [DaggerCategory M]
    [MonoidalLeftAction B M] [DaggerAction B M] {F : A ⥤ B} [F.Monoidal] (h : IsUnitary F) :
    letI := RestrictAction.action F M
    DaggerAction A M := by
  let := RestrictAction.action F M
  refine ⟨fun {X Y} f m => ?_, fun X {_ _} f => acted (F.obj X) f, ?_, ?_⟩
  · change dagger (F.map f ⊵ₗ m) = F.map (dagger f) ⊵ₗ m
    rw [acting,h.map]
  · intro X Y m
    change dagger (δ F X Y ⊵ₗ m ≫ (αₗ (F.obj X) (F.obj Y) m).hom) =
      (αₗ (F.obj X) (F.obj Y) m).inv ≫ μ F X Y ⊵ₗ m
    rw [DaggerCategory.dagger_comp,acting,dagger_assoc,← h.tensor,DaggerCategory.dagger_dagger]
  · intro m
    change dagger (η F ⊵ₗ m ≫ (λₗ[B] m).hom) =
      (λₗ[B] m).inv ≫ ε F ⊵ₗ m
    rw [DaggerCategory.dagger_comp,acting,show dagger (λₗ[B] m).hom = (λₗ[B] m).inv from unit m,
      ← h.unit,DaggerCategory.dagger_dagger]

end CatLib.Unitary.Modules.DaggerAction
