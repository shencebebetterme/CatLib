/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:57:30 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.RestrictAction
public import CatLib.TensorCategory.Unitary.RegularAction

/-! # Detecting unitarity by restricting a dagger action

The action functors at the objects of a module category need only be
jointly faithful. In the regular case evaluation at the unit suffices.
-/

@[expose] public section
namespace CatLib.Unitary.Modules.DaggerAction
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [DaggerCategory C] [DaggerCategory D]

/-- The tensor functor can be tested on any dagger action whose
evaluations jointly distinguish morphisms of the acting category. -/
theorem restrict_iff (M : Type*) [Category* M] [MonoidalLeftAction D M]
    [DaggerCategory M] [DaggerAction D M] (F : C ⥤ D) [F.Monoidal]
    (joint : ∀ {X Y : D} (f g : X ⟶ Y), (∀ m : M, f ⊵ₗ m = g ⊵ₗ m) → f = g) :
    (letI := RestrictAction.action F M; DaggerAction C M) ↔ IsUnitary F := by
  refine ⟨fun h => ?_,restrict M⟩
  let := RestrictAction.action F M
  have : DaggerAction C M := h
  refine ⟨?_,?_,?_⟩
  · intro X Y f
    apply joint
    intro m
    have a := acting f m
    change dagger (F.map f ⊵ₗ m) = F.map (dagger f) ⊵ₗ m at a
    rw [acting] at a
    exact a.symm
  · suffices p : dagger (η F) = ε F by rw [← p,DaggerCategory.dagger_dagger]
    apply joint
    intro m
    have a := unit (C := C) m
    change dagger (η F ⊵ₗ m ≫ (λₗ[D] m).hom) =
      (λₗ[D] m).inv ≫ ε F ⊵ₗ m at a
    rw [DaggerCategory.dagger_comp,acting,show dagger (λₗ[D] m).hom = (λₗ[D] m).inv from
      unit (C := D) m] at a
    exact (cancel_epi (λₗ[D] m).inv).mp a
  · intro X Y
    suffices p : dagger (δ F X Y) = μ F X Y by rw [← p,DaggerCategory.dagger_dagger]
    apply joint
    intro m
    have a := dagger_assoc X Y m
    change dagger (δ F X Y ⊵ₗ m ≫ (αₗ (F.obj X) (F.obj Y) m).hom) =
      (αₗ (F.obj X) (F.obj Y) m).inv ≫ μ F X Y ⊵ₗ m at a
    rw [DaggerCategory.dagger_comp,acting,dagger_assoc] at a
    exact (cancel_epi (αₗ (F.obj X) (F.obj Y) m).inv).mp a

/-- Unitarity is equivalent to the dagger axioms for left multiplication
on the target, restricted along the tensor functor. -/
theorem restrict_regular_iff [UnitaryMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    (letI := RestrictAction.action F D; DaggerAction C D) ↔ IsUnitary F := by
  let := regularLeft D
  apply restrict_iff D F
  intro X Y f g h
  apply (cancel_epi (ρ_ X).hom).mp
  rw [← rightUnitor_naturality f,← rightUnitor_naturality g]
  exact congrArg (fun t => t ≫ (ρ_ Y).hom) (h (𝟙_ D))

end CatLib.Unitary.Modules.DaggerAction
