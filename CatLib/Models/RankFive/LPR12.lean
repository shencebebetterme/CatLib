/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:35:06 +08:00
-/
module

public import CatLib.Models.SlTwo.BosonModification
public import CatLib.Models.SlTwo.Catalog
public import CatLib.Models.SlTwo.Four
public import CatLib.Models.RankFive.Verification
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-!
# Realization of the non-self-dual rank-five ring of dimension twelve

The invertible modification of the SU(2) level-four fusion rule, as in
S. Palcoux, *Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §9.1, is realized here using the homogeneous
monoidal structure of `SlTwo.SU2.Boson.Modified`.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A tensor equivalence between realizations forces equality of their registry names. -/
theorem model_eq_of_equivalent {m n : Model} (P : Realization ℂ (table_laws m))
    (Q : Realization ℂ (table_laws n)) (h : TensorCategory.IsTensorEquivalent ℂ P.C Q.C) :
    m = n := by
  obtain ⟨E,mon,add,lin⟩ := (TensorCategory.isTensorEquivalent_iff ..).mp h
  have t := (categoryTable_of_equivalence (k:=ℂ) E P.labels).trans P.table_eq
  apply eq_of_isomorphic
  change FusionTable.Relabels (table m) (table n)
  have r := (categoryTable_relabels ℂ (P.labels.trans (SimpleClass.equivOfEquivalence E))).trans
    (categoryTable_relabels ℂ Q.labels).symm
  rwa [t,Q.table_eq] at r

namespace LPR12

/-- Registry order is the two invertibles, the two odd weights, and the middle weight. -/
def registryLabels : Equiv.Perm (Fin 5) where
  toFun := ![0,4,1,3,2]
  invFun := ![0,2,4,3,1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem registry : table .lpr12 = (SlTwo.modifiedTable 4).restrict registryLabels.toEmbedding := by
  decide +kernel

theorem iso : (table .lpr12).Isomorphic (SlTwo.modifiedTable 4) :=
  ⟨registryLabels, fun i j l => by rw [registry]; rfl⟩

theorem fpDim_rule (i : Fin 5) : (table .lpr12).fpDim i = SlTwo.qdim 4 (registryLabels i) :=
  (FusionTable.fpDim_relabel (s:=table .lpr12) (t:=SlTwo.modifiedTable 4)
    registryLabels (by intros; rw [registry]; rfl) i).trans
      ((SlTwo.modifiedDimensionCharacter 4).fpDim_eq _)

theorem dimensions : (table .lpr12).fpDim = ![1,1,Real.sqrt 3,Real.sqrt 3,2] := by
  funext i
  rw [fpDim_rule]
  fin_cases i
  · exact SlTwo.qdim_zero 4
  · exact (SlTwo.SU2.qdim_rev 4 0).trans (SlTwo.qdim_zero 4)
  · exact SlTwo.SU2.Four.fundamental
  · exact (SlTwo.SU2.qdim_rev 4 1).trans SlTwo.SU2.Four.fundamental
  · exact SlTwo.SU2.Four.middle

theorem global_dimension : (table .lpr12).globalFPDim = 12 := by
  rw [iso.globalFPDim_eq,SlTwo.modifiedGlobalFPDim,← (SlTwo.SU2.data 4).categoryTable_eq,
    categoryTable_globalFPDim]
  exact SlTwo.SU2.Four.total

/-- All realizations are pseudo-unitary, independently of any choice of associator. -/
theorem pseudoUnitary {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 5 ≃ SimpleClass C) (h : categoryTable ℂ e = table .lpr12) :
    IsPseudoUnitary C := by
  let := SimpleClass.fintype ℂ C
  apply IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
  refine ⟨12,?_⟩
  rw [← categoryTable_globalFPDim ℂ e,h,global_dimension]
  norm_num

/-- The actual modified fusion category at level four. -/
abbrev Category := SlTwo.SU2.Boson.Modified (N:=1) (by decide)

def labels : Fin 5 ≃ SimpleClass Category :=
  registryLabels.trans (SlTwo.SU2.Boson.modifiedLabels (N:=1) (by decide))

theorem categoryTable_eq : categoryTable ℂ labels = table .lpr12 := by
  funext i j l
  change categoryTable ℂ (SlTwo.SU2.Boson.modifiedLabels (N:=1) (by decide))
    (registryLabels i) (registryLabels j) (registryLabels l) = _
  rw [SlTwo.SU2.Boson.table_modified,registry]
  rfl

def realization : Realization.{1,0,0} ℂ (table_laws .lpr12) :=
  Realization.ofTable ℂ _ Category labels categoryTable_eq

theorem dual_label (i : Fin 5) : fusionDualClass ℂ (labels i) = labels (dual .lpr12 i) :=
  (((table_laws .lpr12).simple_labels ℂ labels categoryTable_eq).2 i).symm

theorem dual_pair : fusionDualClass ℂ (labels 2) = labels 3 ∧
    fusionDualClass ℂ (labels 3) = labels 2 := ⟨dual_label 2,dual_label 3⟩

theorem not_level_four (P : Realization ℂ (table_laws .lpr12))
    (Q : Realization ℂ (table_laws .su2Level4)) :
    ¬ TensorCategory.IsTensorEquivalent ℂ P.C Q.C :=
  fun e => (by decide : (.lpr12 : Model) ≠ .su2Level4) (model_eq_of_equivalent P Q e)

theorem not_SU2 : ¬ TensorCategory.IsTensorEquivalent ℂ Category (SlTwo.SU2 4) :=
  not_level_four realization (Realization.ofTable ℂ _ (SlTwo.SU2 4) (SlTwo.SU2.labels 4)
    ((SlTwo.SU2.data 4).categoryTable_eq.trans SlTwo.levelFour_table.symm))

end LPR12
end CatLib.RankFive
