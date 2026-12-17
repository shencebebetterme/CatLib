/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:05:02 +08:00
-/
import CatLib.CategoryTheory.Abelian.EssentialImageCovers

open CategoryTheory Limits CatLib

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

example (P : SimpleProjectiveCovers D) (F : C ⥤ D) [PreservesFiniteColimits F]
    (h : ∀ i, F.essImage (P.obj i)) {Y : D} (finite : HasFiniteLength Y) :
    ∃ Q : ProjectivePresentation Y, F.essImage Q.p :=
  P.presentation_mem_essImage F h finite

example (P : SimpleProjectiveCovers D) (F : C ⥤ D) [F.Full] [PreservesFiniteColimits F]
    (h : ∀ i, F.essImage (P.obj i)) (finite : ∀ Y : D, HasFiniteLength Y) : F.EssSurj :=
  P.essSurj_of_mem_essImage_of_finiteLength F h finite

example (k : Type*) [Field k] [Linear k C] [FiniteAbelianCategory k C]
    (P : SimpleProjectiveCovers C) (F : C ⥤ C) [F.Full] [PreservesFiniteColimits F]
    (h : ∀ i, F.essImage (P.obj i)) : F.EssSurj :=
  P.essSurj_of_mem_essImage k F h

#print axioms essSurj_of_full_of_quotients
#print axioms SimpleProjectiveCovers.presentation_mem_essImage
#print axioms SimpleProjectiveCovers.essSurj_of_mem_essImage_of_finiteLength
#print axioms SimpleProjectiveCovers.essSurj_of_mem_essImage
