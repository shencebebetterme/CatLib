/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:51:10 +08:00
-/
import CatLib.CategoryTheory.Abelian.SubquotientImageFiniteness

open CategoryTheory Limits CatLib

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [FiniteAbelianCategory k C] [LocallyFinite k D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "ImF" => ObjectProperty.FullSubcategory (subquotientImage F)

example : Abelian ImF := inferInstance
example : CatLib.LocallyFinite k ImF := inferInstance
example : PreservesFiniteLimits (subquotientImage F).ι := inferInstance
example : PreservesFiniteColimits (subquotientImage F).ι := inferInstance

include k in
example : ∃ G : ImF, IsSubquotientGenerator G := by
  obtain ⟨G, _, _, gen⟩ := subquotientImage.exists_subquotientGenerator k F
  exact ⟨_, gen⟩

include k in
example : Finite (SimpleClass ImF) := subquotientImage.finite_simples k F

example : FiniteAbelianCategory k ImF ↔ EnoughProjectives ImF :=
  subquotientImage.finiteAbelian_iff_enoughProjectives k F

#check subquotientImage.exists_subquotientGenerator
#check subquotientImage.finite_simples
#check subquotientImage.finiteAbelian_iff_enoughProjectives
#print axioms subquotientImage.exists_subquotientGenerator
#print axioms subquotientImage.finite_simples
#print axioms subquotientImage.finiteAbelian_iff_enoughProjectives
