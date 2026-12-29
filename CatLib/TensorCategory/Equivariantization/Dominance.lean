/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:57:01 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Adjunction
public import CatLib.CategoryTheory.Abelian.Subquotients

/-! # Dominance of the forgetful functor from an equivariantization

An object splits off its orbit sum at the identity summand. This also proves
dominance after precomposing with a chosen equivalence.
-/

@[expose] public section
namespace CatLib.EquivariantObject
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem dominant_forget {G M C : Type*} [Group G] [Fintype G] [Category* M] [Category* C]
    [Abelian C] [CategoricalGroupAction G C] (e : M ≌ EquivariantObject G C) :
    IsDominant (e.functor ⋙ EquivariantObject.forget G C) := by
  intro X
  let Y := (induction G C).obj X
  let u := (EquivariantObject.forget G C).mapIso (e.counitIso.app Y)
  refine ⟨e.inverse.obj Y,X,inductionι G X ≫ u.inv,𝟙 X,?_,inferInstance⟩
  have r : (inductionι G X ≫ u.inv) ≫ u.hom ≫ inductionπ G X = 𝟙 X := by
    rw [Category.assoc,Iso.inv_hom_id_assoc,inductionι_π]
  exact mono_of_mono_fac r

end CatLib.EquivariantObject
