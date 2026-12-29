/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:34:45 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FieldRepresentatives

/-! # The super-Witt comparison in characteristic zero

The same choice of algebraic scalars in the ordinary group determines
the comparison on its superization, including the images of specified
subgroups.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

/-- Comparison with the complex super-Witt quotient. -/
def fieldComparison : SuperWittGroup k ≃+ SuperWittGroup ℂ :=
  ofWittEquiv (Witt.fieldComparison k) (Witt.fieldComparison_ising k)

@[simp] theorem fieldComparison_baseChange (x : WittGroup k) :
    fieldComparison k (baseChange k x) = baseChange ℂ (Witt.fieldComparison k x) :=
  ofWittEquiv_baseChange _ _ _

theorem fieldComparison_map {H : AddSubgroup (WittGroup k)} {J : AddSubgroup (WittGroup ℂ)}
    (e : H.map (Witt.fieldComparison k).toAddMonoidHom = J) :
    (H.map (baseChange k)).map (fieldComparison k).toAddMonoidHom = J.map (baseChange ℂ) := by
  rw [← e,AddSubgroup.map_map,AddSubgroup.map_map]
  exact congrArg (fun f => H.map f) (AddMonoidHom.ext (fieldComparison_baseChange k))

/-- Restrict to the superization of any two corresponding ordinary subgroups. -/
def comparisonSubgroup {H : AddSubgroup (WittGroup k)} {J : AddSubgroup (WittGroup ℂ)}
    (e : H.map (Witt.fieldComparison k).toAddMonoidHom = J) :
    J.map (baseChange ℂ) ≃+ H.map (baseChange k) :=
  (((fieldComparison k).addSubgroupMap (H.map (baseChange k))).trans
    (AddEquiv.addSubgroupCongr (fieldComparison_map k e))).symm

theorem comparisonSubgroup_val {H : AddSubgroup (WittGroup k)} {J : AddSubgroup (WittGroup ℂ)}
    (e : H.map (Witt.fieldComparison k).toAddMonoidHom = J) (x : J.map (baseChange ℂ)) :
    fieldComparison k (comparisonSubgroup k e x).val = x.val :=
  congrArg Subtype.val ((comparisonSubgroup k e).symm_apply_apply x)

end CatLib.SuperWitt
