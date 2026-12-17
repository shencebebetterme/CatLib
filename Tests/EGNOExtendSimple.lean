/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:05:30 +08:00
-/
import CatLib.CategoryTheory.Abelian.ExtendSimple

/-! The extension step for EGNO 7.13.11 works for a general abelian target. -/

open CategoryTheory Limits CatLib

universe w u v u' v'
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D]
    (F G : C ⥤ D) [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Linear k] [PreservesFiniteColimits G]

example [IsAlgClosed k] [FiniteAbelianCategory k C] (proj : ∀ X, Projective (F.obj X))
    (S : C) [Simple S] : Function.Surjective (fun α : F ⟶ G => α.app S) :=
  fun p => exists_natTrans_of_simple k F G proj S p

example [LocallyFinite k C] (P : SimpleProjectiveCovers C) (split : IsSplit k C)
    (proj : ∀ (X : C) [Simple X], Projective (F.obj X))
    (S : C) [Simple S] (p : F.obj S ⟶ G.obj S) : ∃ α : F ⟶ G, α.app S = p :=
  P.exists_natTrans_of_simple k split F G proj S p

#check SimpleProjectiveCovers.induction_on_cover_map
#check SimpleProjectiveCovers.existsUnique_desc
#check SimpleProjectiveCovers.existsUnique_natTrans
#check SimpleProjectiveCovers.exists_natTrans_of_simple
#check exists_natTrans_of_simple
#print axioms SimpleProjectiveCovers.induction_on_cover_map
#print axioms SimpleProjectiveCovers.existsUnique_desc_of_section
#print axioms SimpleProjectiveCovers.existsUnique_desc
#print axioms SimpleProjectiveCovers.existsUnique_natTrans
#print axioms SimpleProjectiveCovers.exists_natTrans_of_simple
#print axioms exists_natTrans_of_simple
