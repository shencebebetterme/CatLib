/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:05:54 +08:00
-/
import CatLib.CategoryTheory.Abelian.CoverPermutation

/-! The cover argument of EGNO 4.2.10 with arbitrary, possibly nonsplit simple objects. -/

open CategoryTheory CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [LocallyFinite k C] (P : SimpleProjectiveCovers C)
    (F : C ⥤ C) [F.Full] [F.PreservesEpimorphisms]
    (σ : Equiv.Perm (SimpleClass C))
    (h : ∀ i : SimpleClass C, Nonempty (F.obj i.rep ≅ (σ i).rep))

include k h in
example (i : SimpleClass C) : ∃ p : P.obj (σ i) ⟶ F.obj (P.obj i), Epi p :=
  P.exists_epi_map_obj k F σ h i

include k h in
example [F.Faithful] [Finite (SimpleClass C)] (i : SimpleClass C) :
    Nonempty (F.obj (P.obj i) ≅ P.obj (σ i)) := P.map_obj_iso k F σ h i

#check CatLib.SimpleProjectiveCovers.map_obj_iso
#print axioms CatLib.ObjectCompositionSeries.length_epi
#print axioms CatLib.isIso_of_epi_permutation
#print axioms CatLib.epi_of_lift_cover
#print axioms CatLib.SimpleProjectiveCovers.exists_epi_map_obj
#print axioms CatLib.SimpleProjectiveCovers.map_obj_iso
