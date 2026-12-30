/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:37:03 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralCharacters
public import CatLib.FusionCategory.Center.Invertible
public import CatLib.FusionCategory.Grading.CenterOrder
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.TensorCategory.CentralAlgebra.Dimension

/-! # Fullness on the pointed subcategory of the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  centerRigid fusionOfCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
    [FusionCategory k C] [IsFusionCategory k (Center C)]
local notation "U" => semisimpleUniversalGradingGroup k C

/-- A fusion center forces the grading order to be invertible. Hence no
prime factor of the abelianization is lost on passing to characters. -/
theorem card_forgetUnits_ker_of_fusion_center :
    Nat.card (forgetUnits C).ker = Nat.card (Abelianization U) := by
  have d : ¬ ringChar k ∣ Nat.card (Abelianization U) := fun h =>
    semisimpleUniversalGradingGroup_card_ne_zero k C
      ((CharP.cast_eq_zero_iff k (ringChar k) _).mpr (h.trans (commutator U).index_dvd_card))
  rw [card_forgetUnits_ker_eq_ordCompl k C (ringChar k),
    Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem forgetUnits_injective_iff_perfect_of_fusion_center :
    Function.Injective (forgetUnits C) ↔ commutator U = ⊤ := by
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one, card_forgetUnits_ker_of_fusion_center k C,
    ← Subgroup.index_eq_one, Subgroup.index_eq_card]
  rfl

variable [Fintype (SimpleClass (Center C))]
local notation "S" => invertibles k (Center C)

/-- On the pointed sector, detecting the tensor unit is sufficient for
full faithfulness of the forgetful functor. -/
theorem pointed_forget_full_iff_injective :
    ((S).property.ι ⋙ Center.forget C).Full ↔ Function.Injective (forgetUnits C) := by
  rw [forgetUnits_injective_iff k, ← unique_unit_lift_iff k]
  let J := (S).property.ι
  let F := J ⋙ Center.forget C
  let := AdmitsFusion.ofExisting k (S).Category
  let := AdmitsFusion.ofExisting k C
  constructor
  · rintro full Z ⟨e⟩
    have inv := (invertible_iff Z).mpr (isTensorInvertible_unit.of_iso e.symm)
    let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit k
    let := inv.simple
    have mem : (S).property Z := (S).property.prop_of_iso (SimpleClass.repOfIso Z)
      (((S).simple_rep _).mpr (inv.of_iso (SimpleClass.repOfIso _).symm))
    let : F.Full := full
    let i := F.preimageIso (X := ⟨Z,mem⟩) (Y := 𝟙_ (S).Category)
      (e ≪≫ Functor.Monoidal.εIso F)
    exact ⟨J.mapIso i ≪≫ (Functor.Monoidal.εIso J).symm⟩
  intro det
  refine TensorCategory.full_of_forall_hom_unit_eq_zero k F fun X hx f hf => ?_
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (F.obj X) := ((invertibles_pointed k (Center C) X hx).map F).simple
  let := isIso_of_hom_simple hf
  obtain ⟨i⟩ := det (J.obj X) ⟨asIso f⟩
  exact ⟨J.preimageIso (i ≪≫ Functor.Monoidal.εIso J)⟩

/-- The universal grading group can be nontrivial. It suffices, and is
necessary, that its abelianization be trivial. -/
theorem pointed_forget_full_iff_perfect :
    ((S).property.ι ⋙ Center.forget C).Full ↔
      commutator (semisimpleUniversalGradingGroup k C) = ⊤ :=
  (pointed_forget_full_iff_injective k C).trans
    (forgetUnits_injective_iff_perfect_of_fusion_center k C)

end CatLib.FusionCenter
