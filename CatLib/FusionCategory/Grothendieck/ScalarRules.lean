/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:24:59 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.SubcategoryLattice

/-! # Comparing fusion rules across ground fields

A bijection preserving the multiplication tensor already identifies
the unit, all Perron dimensions, and the lattice of fusion subcategories.
This generalizes the proofs in Ce Shen's `RulesEquiv` and `BraidedComparison`
to a common interface independent of the tensor and scalar comparison data.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k l : Type*} [Field k] [Field l]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory l D]

/-- The coefficient identity for a specified bijection of simple classes. -/
abbrev PreservesFusionRules (k l : Type*) [Field k] [Field l]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory l D]
    (e : SimpleClass C ≃ SimpleClass D) : Prop :=
  ∀ i j t, categoryRule k C i j t = categoryRule l D (e i) (e j) (e t)

namespace PreservesFusionRules
variable {e : SimpleClass C ≃ SimpleClass D} (h : PreservesFusionRules k l e)
include h

theorem symm : PreservesFusionRules l k e.symm := by
  intro i j t
  rw [h,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]

theorem table {n : ℕ} (a : Fin n ≃ SimpleClass C) :
    categoryTable k a = categoryTable l (a.trans e) :=
  funext fun i => funext fun j => funext fun t => h (a i) (a j) (a t)

variable [IsAlgClosed k] [IsAlgClosed l]

theorem unit : e (fusionUnitClass k) = fusionUnitClass l := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype l D
  let y := fusionUnitClass (C:=D) l
  have q := h (fusionUnitClass k) (e.symm y) (e.symm y)
  rw [(categoryFusionSystem k).one_left,ite_eq_left rfl,
    e.apply_symm_apply,(categoryFusionSystem l).one_right] at q
  exact of_not_not fun hn => one_ne_zero (q.trans (ite_eq_right hn))

theorem dual (i : SimpleClass C) : e (fusionDualClass k i) = fusionDualClass l (e i) := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype l D
  have q := h i (fusionDualClass k i) (fusionUnitClass k)
  rw [(categoryFusionSystem k).dual_one,ite_eq_left rfl,h.unit,
    (categoryFusionSystem l).dual_one] at q
  exact of_not_not fun hn => one_ne_zero (q.trans (ite_eq_right hn))

theorem globalFPDim : fusionGlobalFPDim (C:=C) k = fusionGlobalFPDim (C:=D) l := by
  let := SimpleClass.fintype k C
  let a := (Fintype.equivFin (SimpleClass C)).symm
  rw [← categoryTable_globalFPDim k a,h.table,categoryTable_globalFPDim]

theorem fpDim (i : SimpleClass C) :
    fusionFPDim k i.rep = fusionFPDim l (e i).rep := by
  let := SimpleClass.fintype k C
  let a := (Fintype.equivFin (SimpleClass C)).symm
  obtain ⟨j,rfl⟩ := a.surjective i
  rw [← categoryTable_fpDim k a,h.table,categoryTable_fpDim]
  rfl

def pull (S : ClosedSimpleClasses l D) : ClosedSimpleClasses k C :=
  .ofTensorClosed k (fun i => S.mem (e i)) (by rw [h.unit]; exact S.unit)
    (fun i j t hi hj nz => S.mul _ _ _ hi hj (mt (h i j t).trans nz))

def subcategories : ClosedSimpleClasses l D ≃o ClosedSimpleClasses k C := by
  refine ⟨⟨h.pull,h.symm.pull,?_,?_⟩,?_⟩
  · intro S
    apply SetLike.ext
    intro i
    change S.mem (e (e.symm i)) ↔ S.mem i
    rw [e.apply_symm_apply]
  · intro T
    apply SetLike.ext
    intro i
    change T.mem (e.symm (e i)) ↔ T.mem i
    rw [e.symm_apply_apply]
  intro S T
  constructor
  · intro le j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact @le i hj
  exact fun le i hi => @le (e i) hi

end PreservesFusionRules

variable [IsAlgClosed k] [IsAlgClosed l]
    (r : FusionTable.Relabels (categoryRule k C) (categoryRule l D))
include r

theorem FusionTable.Relabels.globalFPDim :
    fusionGlobalFPDim (C:=C) k = fusionGlobalFPDim (C:=D) l :=
  PreservesFusionRules.globalFPDim r.choose_spec

theorem FusionTable.Relabels.subcategories :
    Nonempty (ClosedSimpleClasses l D ≃o ClosedSimpleClasses k C) :=
  ⟨PreservesFusionRules.subcategories r.choose_spec⟩

end CatLib
