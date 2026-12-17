/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:36:46 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionRing.Grading.DoubleCosetQuotient

/-! # Nilpotence criteria for double-coset gradings of fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleCosetGrading
open CategoryTheory DoubleCosetSupport
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] {H : Subgroup G}
local notation "B" => fusionBasedRingData (C := C) k
variable (grading : DoubleCosetGrading (fusionBasedRingData (C := C) k) H)

/-- Objects in the neutral component, including finite sums. -/
def neutral : ObjectProperty C := simpleSupport {i | grading.degree i = DoubleCoset.mk H H 1}

theorem neutral_terminates_iff (m : ℕ) :
    grading.NeutralTerminates m ↔ ∀ X : C, adjointSubcategory^[m] grading.neutral X → IsSumOfTensorUnits X := by
  have e : adjointSubcategory^[m] grading.neutral =
      simpleSupport ((B).adjointSupport^[m] {i | grading.degree i = DoubleCoset.mk H H 1}) := by
    induction m with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, adjointSubcategory_support k,
        Function.iterate_succ_apply']
  have u : {i | (B).basis i = 1} = ({fusionUnitClass k} : Set (SimpleClass C)) := by
    ext i
    change fusionClassBasis k i = 1 ↔ i = fusionUnitClass k
    rw [← fusionClassBasis_unit k, (fusionClassBasis k).injective.eq_iff]
  rw [NeutralTerminates, u, e]
  exact ⟨fun h X hx => (simpleSupport_unit_iff k X).mp (fun i hi => h (hx i hi)),
    fun h i hi => (simpleSupport.rep_iff _ i).mp ((simpleSupport_unit_iff k i.rep).mpr
      (h _ ((simpleSupport.rep_iff _ i).mpr hi)))⟩

variable {grading}

/-- Upper bound in terms of the defect and the neutral component. -/
theorem fusion_upper_bound {n m : ℕ} (term : normalSeries H n = H)
    (neutralTerm : ∀ X : C, adjointSubcategory^[m] grading.neutral X → IsSumOfTensorUnits X) :
    ∀ X : C, tensorUpperCentral (n+m) X ↔ IsSumOfTensorUnits X :=
  (tensorUpperCentral_trivial_iff k C _).mpr
    (upper_bound term ((grading.neutral_terminates_iff m).mpr neutralTerm))

/-- Under full simple products the nilpotence test is also necessary. -/
theorem FullProducts.fusion_nilpotent_iff (full : grading.FullProducts) :
    IsNilpotentFusion C ↔ H.IsSubnormal ∧
      ∃ m : ℕ, ∀ X : C, adjointSubcategory^[m] grading.neutral X → IsSumOfTensorUnits X := by
  rw [isNilpotentFusion_iff_basedRing k C, full.nilpotent_iff (fusionBasedRingData_isFusion k).2]
  exact and_congr_right fun _ => exists_congr grading.neutral_terminates_iff

end CatLib.DoubleCosetGrading
