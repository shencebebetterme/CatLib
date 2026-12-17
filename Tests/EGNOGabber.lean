/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:14:23 +08:00
-/
import CatLib.CategoryTheory.Abelian.Gabber

open CategoryTheory CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

section
variable [LocallyFinite k C] {G : C} (gen : IsSubquotientGenerator G)
include gen

example : FiniteAbelianCategory k C := gen.finiteAbelian k

example : ∃ P : C, Projective P ∧ IsSeparator P := gen.exists_projective_separator k

end

example [FiniteAbelianCategory k C] {D : Type*} [Category* D] [Abelian D] [Linear k D]
    [LocallyFinite k D] (F : C ⥤ D) [F.Additive] [F.PreservesEpimorphisms] :
    FiniteAbelianCategory k (subquotientImage F).FullSubcategory :=
  subquotientImage.finiteAbelian_of_locallyFinite k F

#print axioms IsEssentialEpi.exists_restriction
#print axioms IsEssentialEpi.hom_bound
#print axioms IsEssentialEpi.exists_maximal
#print axioms IsEssentialEpi.isIso_of_hom_bound
#print axioms IsEssentialEpi.projective_of_maximal
#print axioms IsSubquotientGenerator.exists_cover
#print axioms IsSubquotientGenerator.finiteAbelian
#print axioms IsSubquotientGenerator.exists_projective_separator
#print axioms subquotientImage.finiteAbelian_of_locallyFinite
