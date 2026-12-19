/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:36:43 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneGeneratorProbe

/-! # The finite vector dual of a linear abelian category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe l v
variable {k : Type l} [Field k] {P : Type*} [Category.{v} P] [Abelian P] [Linear k P]
set_option backward.isDefEq.respectTransparency false
/-- Finite-dimensional values distinguish the dual of a finite abelian
category from its ind-completion. -/
def finiteValues (k : Type l) [Field k] (P : Type*) [Category.{v} P] [Abelian P] [Linear k P] :
    ObjectProperty (RightExactLinearFunctor k P (ModuleCat.{v} k)) :=
  fun F => ∀ p, Module.Finite k (F.obj.obj p)

abbrev FiniteVectorDual (k : Type l) [Field k] (P : Type*) [Category.{v} P] [Abelian P] [Linear k P] :=
  (finiteValues k P).FullSubcategory

theorem finiteValues_of_epi (F : RightExactLinearFunctor k P (ModuleCat.{v} k))
    {p : P} {V : ModuleCat.{v} k} [Module.Finite k V] (g : V ⟶ F.obj.obj p)
    [Epi g] : Module.Finite k (F.obj.obj p) :=
  Module.Finite.of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp inferInstance)


end CatLib
