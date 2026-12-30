/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:42:58 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Subquotients
public import CatLib.TensorCategory.Module.SeparableAlgebra

/-! # Dominance of the free functor for a separable monad -/

@[expose] public section
namespace CatLib
open CategoryTheory
variable {C : Type*} [Category* C]

theorem IsDominant.of_retracts {D : Type*} [Category* D] {F : C ⥤ D}
    (h : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))) : IsDominant F := by
  intro Y
  obtain ⟨X,⟨r⟩⟩ := h Y
  exact ⟨X,Y,r.i,𝟙 _,inferInstance,inferInstance⟩

theorem MonadSeparation.free_dominant {T : Monad C} (s : MonadSeparation T) :
    IsDominant T.free :=
  .of_retracts fun M => ⟨M.A,⟨s.freeRetract M⟩⟩

theorem RightModules.free_dominant [MonoidalCategory C] {A : C} [MonObj A]
    (sep : IsSeparableAlgebraObject A) : IsDominant (rightModuleMonad A).free :=
  sep.separation.free_dominant

end CatLib
