/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:39:54 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.UnitaryModel
public import CatLib.Models.FiniteGroupRepresentations.PointedDual
public import CatLib.FusionCategory.Grading.PrimeCentralRepresentation
public import CatLib.FusionCategory.Pointed.GroupRule
public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling
import CatLib.TensorCategory.SimpleGroup.Properties

/-! # Marked unitary categories for finite abelian group rules

The characters of a finite abelian group form a copy of the group
itself. Numbering the unitary irreducibles by any prescribed group
table gives a realization with the original simple labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable (G : Type) [CommGroup G] [Finite G] [DecidableEq G]

theorem abelian_group_rule : Relabels (ofMul G) (categoryRule ℂ (FDRep ℂ G)) := by
  let := Fintype.ofFinite G
  let C := FDRep ℂ G
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := SimpleClass.fintype ℂ C
  have pt := pointed_of_commutative (K := ℂ) (G := G)
  obtain ⟨e⟩ := (pointed_dual G pt).2
  exact (pt.isGroupOfSimples.comp_mulEquiv e.symm).relabels ℂ

def abelian_unitary {n : ℕ} {t : FusionTable n} {a d} (h : t.Laws a d)
    (r : Relabels t (ofMul G)) : UnitaryRealization.{1,0} h := by
  let p := (r.trans (abelian_group_rule G)).symm.exists_categoryTable
  exact unitaryRealization h p.choose p.choose_spec

end CatLib.FiniteGroupRepresentations
