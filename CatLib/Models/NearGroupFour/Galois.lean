/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:58:14 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Realization
public import CatLib.Models.NearGroupFour.Choices
public import CatLib.FusionCategory.FusionMultiplicity.Specialization

/-! # Galois realizations on the two near-group rows of order four -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Galois
open CategoryTheory FusionMultiplicity Coeff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1150000

variable (s : Shape) (σ : ℂ ≃+* ℂ)

/-- The original verified integral symbols evaluated on the positive branch. -/
def form : (rules s).RigidForm ℂ where
  data := (certificate s).recoupling
  dual := dual s
  invol := involutive s
  uniqueVac := vacuum_unique s
  invertible a := isUnit_iff_ne_zero.mpr ((certificate s).vacuum_ne a)
  snake := (certificate s).vacuum_eq

abbrev fiber := (form s).map σ.toRingHom
abbrev coefficients : Solution s := (fiber s σ).data
abbrev Space := (fiber s σ).Space

instance : RigidCategory (Space s σ) := (fiber s σ).rigid
instance : FusionCategory ℂ (Space s σ) := (fiber s σ).fusion

def realization : FusionTable.Realization.{1,0} ℂ (RankFive.table_laws (row s)) :=
  .ofTable ℂ _ (Space s σ) _ (solution_table s (coefficients s σ))

theorem vacuum :
    (shape s).cross (coefficients s σ) 0 0 = σ positiveVacuum := by
  rw [NearGroup.cross,(shape s).zero]
  change σ ((certificate s).recoupling.F 4 4 4 4 (0,0,0) (0,0,0)) = _
  apply congrArg σ
  have d : dual s 4 = 4 := by cases s <;> rfl
  have hv := ((certificate s).vacuum 4).1
  rw [d,ite_eq_left rfl] at hv
  change (channels s).supported (((arithmetic s).symbols s).F value 4) 4 4 4 4
    (0,0,0) (0,0,0) = positiveVacuum
  rw [(certificate s).evaluation.forward,hv,value_invDim,positiveVacuum]
  ring

/-- The mixed slot on a cyclic generator is the chosen fourth root of unity. -/
theorem cyclic_phase :
    (shape .cyclic).gXg (coefficients .cyclic σ) 1 1 = σ Complex.I := by
  change σ ((channels .cyclic).supported
    (((arithmetic .cyclic).symbols .cyclic).F value 4)
      1 4 1 4 (4,0,0) (4,0,0)) = _
  apply congrArg σ
  have hw : (channels .cyclic).supported
      ((arithmetic .cyclic).symbols .cyclic).numerator
      1 4 1 4 (4,0,0) (4,0,0) = (((0,4),(0,0)),0) := by decide +kernel
  rw [(certificate .cyclic).evaluation.forward,hw]
  norm_num [value,cyclotomic,base]

end CatLib.NearGroupFour.Galois
