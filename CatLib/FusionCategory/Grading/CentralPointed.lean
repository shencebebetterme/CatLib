/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:59:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DiagonalSupport
public import CatLib.FusionCategory.Grading.CentralUnitExtension
public import CatLib.FusionCategory.Center.CharacterVacuum
public import CatLib.TensorCategory.CentralAlgebra.Dimension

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

theorem unit_lift (Y : Center C) (f : Y.1 ≅ 𝟙_ C) : Nonempty (Y ≅ 𝟙_ (Center C)) := by
  by_contra ne
  obtain ⟨H,fin,many,_,γ,sur⟩ := TensorIdentityAut.exists_cyclic_grading_of_unit_lift k Y f ne
  obtain ⟨x,hx⟩ := exists_ne (1 : H)
  obtain ⟨i,rfl⟩ := sur x
  exact hx (a.degree_one h γ i)

variable [CharZero k] [Fintype (SimpleClass (Center C))]
local notation "S" => invertibles k (Center C)

theorem pointed_forget_full :
    ((S).property.ι ⋙ Center.forget C).Full := by
  let J := (S).property.ι
  let F := J ⋙ Center.forget C
  let := AdmitsFusion.ofExisting k (S).Category
  let := AdmitsFusion.ofExisting k C
  refine TensorCategory.full_of_forall_hom_unit_eq_zero k F fun X hx f hf => ?_
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (F.obj X) := ((invertibles_pointed k (Center C) X hx).map F).simple
  let := isIso_of_hom_simple hf
  obtain ⟨i⟩ := a.unit_lift h (J.obj X) (asIso f)
  exact ⟨J.preimageIso (i ≪≫ Functor.Monoidal.εIso J)⟩

theorem lift_injective {i j : SimpleClass (Center C)}
    (hi : IsTensorInvertible i.rep) (hj : IsTensorInvertible j.rep)
    (f : i.rep.1 ≅ j.rep.1) : i = j := by
  let := a.pointed_forget_full h
  let X : (S).Category := ⟨i.rep,((S).simple_rep _).mpr hi⟩
  let Y : (S).Category := ⟨j.rep,((S).simple_rep _).mpr hj⟩
  let F := (S).property.ι ⋙ Center.forget C
  let g := F.preimageIso (X := X) (Y := Y) f
  exact SimpleClass.eq_of_nonempty_rep_iso ⟨(S).property.ι.mapIso g⟩

end CatLib.FusionTable.DiagonalSupport
