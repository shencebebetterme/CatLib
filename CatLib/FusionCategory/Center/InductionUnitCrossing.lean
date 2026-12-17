/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:15:42 +08:00
-/
module

public import CatLib.FusionCategory.Center.PureCrossing
public import CatLib.FusionCategory.Center.UnitRankOneCenter
public import CatLib.FusionCategory.Center.EnvelopingInternalHom

/-! # The half-braiding of the induced unit (EGNO Lemma 9.2.4)

The comparison at the unit is independent of the test object Y. The
right side of (9.6) is the image under the orbit functor of the map
of free Hopf bimodules (7.55), with unitors and associators displayed.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open InternalHochschild InternalHochschild.RegularEnvelopingAction
open scoped MonoidalLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  {E : Type*} [Category.{u} E] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (T : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))
  {I : C ⥤ Center C} (adj : Center.forget C ⊣ I)

local notation "U" => 𝟙_ C
local notation "P" => T.tensor.obj
local notation "IZ" => I.obj (U)

/-- The underlying identification with the tensor image of [1,1]. -/
def inductionUnitComparison : H (U) ⊙ₗ (U) ≅ (IZ).1 :=
  (BimoduleFunctor.forget.mapIso (unitRankOneBimoduleIso T r h adj)).app (U) ≪≫ λ_ (IZ).1

/-- EGNO (9.6) with the book's orientation of the half-braiding. This
works with any choice of internal Homs and any right adjoint I. -/
theorem inductionUnit_crossing (Y : C) :
    let e := inductionUnitComparison T r h adj
    ((IZ).2.β Y).inv =
      Y ◁ e.inv ≫
      (translateLeft (P) r Y _).inv ≫
      (αₗ ((P).obj (Y, mop (U))) (H (U)) (U)).inv ≫
      ((ρ h (exterior (P)) (exteriorOrbit (P) r)).app Y).hom.f ⊵ₗ (U) ≫
      (αₗ ((P).obj ((U), mop Y)) (H (U)) (U)).hom ≫
      (translateRight (P) r Y _).hom ≫ e.hom ▷ Y := by
  let e := inductionUnitComparison T r h adj
  have a : (tensorCrossing (P) r (unitRankOne h) Y).hom ≫ e.hom ▷ Y =
      Y ◁ e.hom ≫ ((IZ).2.β Y).inv :=
    tensorCrossing_regular r (unitRankOne h) (Z := (IZ)) (unitRankOneBimoduleIso T r h adj).hom Y
  rw [tensorCrossing_eq_map_ρ, Category.assoc, Category.assoc, Category.assoc, Category.assoc] at a
  dsimp only
  rw [a, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end CatLib.HopfBimodule
