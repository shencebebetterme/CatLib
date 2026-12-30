/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:14:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralPointed

/-! # The crossing of a pointed central image

Under diagonal support the forgetful functor is full on central lines.
Applying fullness to an identity compares a specified central lift
with the ambient braiding, first on a line and then on sums of lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.DiagonalSupport
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] [BraidedCategory C]
    {n : ℕ} {e : Fin n ≃ SimpleClass C} {t : FusionTable n}
    (a : t.DiagonalSupport) (h : categoryTable k e = t)
include a h

theorem line_crossing {Z : Center C} (inv : IsTensorInvertible Z) (X : C) :
    (Z.2.β X).hom = (β_ Z.1 X).hom := by
  let := SimpleClass.fintype k (Center C)
  let S := invertibles k (Center C)
  let := a.pointed_forget_full h
  have mem (Y : Center C) (i : IsTensorInvertible Y) : S.property Y := by
    unfold S
    rw [invertibles_property]
    exact fun _ _ _ inc => inc _ i
  let A : S.Category := ⟨Z,mem _ inv⟩
  let B : S.Category := ⟨(Center.ofBraided C).obj Z.1,
    mem _ ((inv.map (Center.forget C)).map (Center.ofBraided C))⟩
  let F := S.property.ι ⋙ Center.forget C
  obtain ⟨f,eq⟩ := F.map_surjective (X := A) (Y := B) (𝟙 Z.1)
  let g := S.property.ι.map f
  change g.f = 𝟙 Z.1 at eq
  have comm := g.comm X
  erw [eq,id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id] at comm
  exact comm.symm

theorem pointed_crossing {D : Type*} [Category* D] [FusionCategory k D]
    (pt : IsPointedTensorCategory (C := D))
    (J : D ⥤ Center C) [J.Monoidal] [J.Additive] (V : D) (X : C) :
    ((J.obj V).2.β X).hom = (β_ (J.obj V).1 X).hom := by
  apply Semisimple.map_ext_simple (J ⋙ Center.forget C ⋙ tensorRight X)
    (IsMultifusionCategory.semisimple k V)
  intro i f
  change (J.map f).f ▷ X ≫ _ = (J.map f).f ▷ X ≫ _
  rw [(J.map f).comm X,braiding_naturality_left,a.line_crossing h ((pt i.rep inferInstance).map J)]

end CatLib.FusionTable.DiagonalSupport
