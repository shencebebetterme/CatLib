/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:59:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DiagonalSupport
public import CatLib.FusionCategory.Center.PointedForget

/-! # Faithful recovery of central lines under diagonal support

A lift of the tensor unit would give a nontrivial cyclic grading.
With diagonal support this is impossible, so forgetting the half-braiding
is fully faithful on the fusion subcategory of central invertibles.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.DiagonalSupport
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {n : ℕ}
    {t : FusionTable n} (a : t.DiagonalSupport)
    {e : Fin n ≃ SimpleClass C} (h : categoryTable k e = t)

include a h

theorem forgetUnits_injective : Function.Injective (forgetUnits C) := by
  let := a.universal_trivial h
  have eq := FusionGrading.identityAut_eq_one_of_subsingleton k C
  exact (forgetUnits_injective_iff k).mpr ⟨fun s t => (eq s).trans (eq t).symm⟩

theorem unit_lift (Y : Center C) (f : Y.1 ≅ 𝟙_ C) : Nonempty (Y ≅ 𝟙_ (Center C)) :=
  (unique_unit_lift_iff k).mpr ((forgetUnits_injective_iff k).mp
    (a.forgetUnits_injective h)) Y ⟨f⟩

theorem lift_injective {i j : SimpleClass (Center C)}
    (hi : IsTensorInvertible i.rep) (hj : IsTensorInvertible j.rep)
    (f : i.rep.1 ≅ j.rep.1) : i = j :=
  SimpleClass.eq_of_nonempty_rep_iso
    (reflect_invertible_iso (a.forgetUnits_injective h) hi hj f)

variable [CharZero k] [Fintype (SimpleClass (Center C))]
local notation "S" => invertibles k (Center C)

theorem pointed_forget_full : ((S).property.ι ⋙ Center.forget C).Full :=
  (pointed_forget_full_iff_injective k C).mpr (a.forgetUnits_injective h)

end CatLib.FusionTable.DiagonalSupport
