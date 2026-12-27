/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:45:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.Resize
public import CatLib.FusionCategory.IndecomposablePresentation

/-! # Resizing a semisimple module category to the universe of the field

Finite-dimensional morphism spaces allow one to apply module
reconstruction without first identifying the Hom universes.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v

theorem LinearAction.resize_semisimple (k : Type u) [Field k]
    (C : Type*) [Category* C] [MonoidalCategory C] [Abelian C] [Linear k C]
    (M : Type v) [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=C) (M:=M)) :
    ∃ (N : Type v) (_ : Category.{u} N) (_ : Abelian N) (_ : Linear k N)
      (_ : MonoidalLeftAction C N) (_ : LinearModuleCategory C N k)
      (_ : FiniteAbelianCategory k N) (e : ModuleEquivalence C N M),
      e.toFunctor.Linear k ∧ (∀ n : N, IsFiniteSemisimple n) ∧
      IsIndecomposableSemisimpleAction (C:=C) (M:=N) := by
  let : LocallySmall.{u} M :=
    ⟨fun x y => ⟨_, ⟨(Module.finBasis k (x ⟶ y)).equivFun.toEquiv⟩⟩⟩
  obtain ⟨N,_,_,_,_,_,_,_,e,lin⟩ := LinearAction.resize.{u} (k:=k) (C:=C) (R:=M)
    (fun _ _ _ => projective_of_semisimple ss _)
  let : e.toFunctor.asEquivalence.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,e,lin,isFiniteSemisimple_of_equivalence e.toFunctor.asEquivalence ss,
    e.indecomposable_of_equivalence ss irr⟩

end CatLib
