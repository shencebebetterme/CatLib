/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:15:44 +08:00
-/
import CatLib.FusionCategory.Center.PointedForget
import CatLib.FusionCategory.Grading.CentralUnitDegrees

/-! # Central invertibles and the characteristic of the ground field -/

open CategoryTheory CatLib CatLib.FusionCenter CatLib.ClosedSimpleClasses
open scoped Classical
attribute [local instance] centerRigid fusionOfCenter ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
local notation "U" => semisimpleUniversalGradingGroup k C

example : (Nat.card (forgetUnits C).ker : k) ≠ 0 :=
  card_forgetUnits_ker_ne_zero k C

example (p : ℕ) [CharP k p] :
    Nat.card (forgetUnits C).ker = ordCompl[p] (Nat.card (Abelianization U)) :=
  card_forgetUnits_ker_eq_ordCompl k C p

example [CharP k 2] :
    Function.Injective (forgetUnits C) ↔ IsPGroup 2 (Abelianization U) :=
  forgetUnits_injective_iff_isPGroup k C 2

section
variable [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
    (h : γ.IsUniversal)

include h in
example (p : ℕ) [Fact p.Prime] [CharP k p] :
    Function.Injective (unitRestriction k C) ↔
      IsPGroup p (Abelianization G ⧸ γ.centralDegree.range) :=
  h.unitRestriction_injective_iff_isPGroup p

include h in
example [CharP k 2] (S : Sylow 2 (Abelianization G)) :
    (unitRestriction k C).flip.ker =
      (S : Subgroup (Abelianization G)).comap γ.centralDegree :=
  h.unitRestriction_flip_ker_charP S

example [IsFusionCategory k (Center C)] [CharP k 2] (f : γ.IsFaithful) :
    ¬ 2 ∣ Nat.card G :=
  fun d => γ.card_ne_zero_of_fusion_center f ((CharP.cast_eq_zero_iff k 2 _).mpr d)
end

variable [IsFusionCategory k (Center C)]

example : (Nat.card U : k) ≠ 0 := semisimpleUniversalGradingGroup_card_ne_zero k C

example : Nat.card (forgetUnits C).ker = Nat.card (Abelianization U) :=
  card_forgetUnits_ker_of_fusion_center k C

example [Fintype (SimpleClass (Center C))] :
    ((invertibles k (Center C)).property.ι ⋙ Center.forget C).Full ↔ commutator U = ⊤ :=
  pointed_forget_full_iff_perfect k C

#print axioms CatLib.FusionGrading.IsUniversal.metric_central_units_iff_of_fusion_center
#print axioms CatLib.FusionCenter.pointed_forget_full_iff_perfect
#print axioms CatLib.FusionCenter.forgetUnits_injective_iff_isPGroup
