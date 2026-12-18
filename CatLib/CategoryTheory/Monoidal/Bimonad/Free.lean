/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:43:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Adjunction

/-! # The free opmonoidal functor and comparison identities -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (T : Monad C) [IsBimonad T]

scoped instance freeOplax : T.free.OplaxMonoidal where
  η := ⟨η T.toFunctor,IsBimonad.mul_one.symm⟩
  δ X Y := ⟨δ T.toFunctor X Y,IsBimonad.mul_tensor X Y |>.symm⟩
  δ_natural_left f X := by
    apply T.forget.map_injective
    exact δ_natural_left T.toFunctor f X
  δ_natural_right X f := by
    apply T.forget.map_injective
    exact δ_natural_right T.toFunctor X f
  oplax_associativity X Y Z := by
    apply T.forget.map_injective
    exact associativity T.toFunctor X Y Z
  oplax_left_unitality X := by
    apply T.forget.map_injective
    exact left_unitality T.toFunctor X
  oplax_right_unitality X := by
    apply T.forget.map_injective
    exact right_unitality T.toFunctor X

scoped instance adjMonoidal : T.adj.IsMonoidal where
  leftAdjoint_ε := by
    simp only [Monad.adj_unit]
    change 𝟙 _ = T.η.app _ ≫ η T.toFunctor
    exact IsBimonad.unit_one.symm
  leftAdjoint_μ M N := by
    simp only [Monad.adj_unit,Monad.adj_counit]
    change 𝟙 _ = T.η.app (M.A ⊗ N.A) ≫ δ T.toFunctor _ _ ≫ (M.a ⊗ₘ N.a)
    rw [IsBimonad.unit_tensor_assoc,tensorHom_comp_tensorHom,M.unit,N.unit]
    simp

theorem extend_unit (X Y : C) :
    T.map (T.η.app X ⊗ₘ T.η.app Y) ≫ (T.free.obj X ⊗ T.free.obj Y).a = δ T.toFunctor X Y := by
  change _ ≫ δ T.toFunctor _ _ ≫ (T.μ.app X ⊗ₘ T.μ.app Y) = _
  rw [← δ_natural_assoc,tensorHom_comp_tensorHom,T.right_unit,T.right_unit]
  simp

open Functor.LaxMonoidal Functor.Monoidal
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]

theorem comparison_forget_μ (X Y : D) :
    μ (Monad.comparison a ⋙ a.toMonad.forget) X Y = μ U X Y :=
  Category.id_comp _

theorem comparison_forget_ε :
    ε (Monad.comparison a ⋙ a.toMonad.forget) = ε U :=
  Category.id_comp _

theorem comparison_free_δ (X Y : C) :
    δ (F ⋙ Monad.comparison a) X Y = δ a.toMonad.free X Y := rfl

theorem comparison_free_η :
    η (F ⋙ Monad.comparison a) = η a.toMonad.free := rfl

end CatLib.Bimonad
