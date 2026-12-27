/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:18:37 +08:00
-/
module

public import CatLib.CategoryTheory.CenterLift
public import CatLib.CategoryTheory.Monoidal.RelativeCentralLift
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.TensorCategory.Center.RelativeRigidUnit

/-! # The two central actions on a relative Drinfeld center

An object of the source center crosses a relative object by the inverse of
the latter's relative half-braiding. This lifts the existing push functor
to the Drinfeld center of the relative center. It reverses braiding and
centralizes the other lifted action, the restriction of the target center.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter
open CategoryTheory Category MonoidalCategory RelativeHalfBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : D ⥤ C) [F.Monoidal]

/-- A relative crossing commutes with crossings transported from the source. -/
theorem cross_mapCrossing (P : RelativeCenter F) {U V : D} (b : U ⊗ V ≅ V ⊗ U) :
    P.1 ◁ (mapCrossing F b).hom ≫ (crossTests (P.2.β V) (P.2.β U)).hom =
      (crossTests (P.2.β U) (P.2.β V)).hom ≫ (mapCrossing F b).hom ▷ P.1 := by
  have h (X Y : D) : P.1 ◁ μ F X Y ≫ (P.2.β (X ⊗ Y)).hom =
      (crossTests (P.2.β X) (P.2.β Y)).hom ≫ μ F X Y ▷ P.1 := by
    simpa [crossTests] using P.2.monoidal X Y
  apply (cancel_mono (μ F V U ▷ P.1)).mp
  rw [assoc, ← h V U, ← assoc, ← whiskerLeft_comp, assoc, ← comp_whiskerRight]
  rw [mapCrossing_hom, assoc, assoc, δ_μ, comp_id, whiskerLeft_comp, assoc,
    P.2.naturality, ← assoc, h, assoc, comp_whiskerRight]

/-- The relative exchange at a central object is itself a relative morphism. -/
def pushExchange (Z : Center D) (P : RelativeCenter F) :
    P ⊗ (push F).obj Z ≅ (push F).obj Z ⊗ P :=
  isoMk (P.2.β Z.1) (fun U => by
    let b := mapCrossing F (Z.2.β U)
    change (P.2.β Z.1).hom ▷ F.obj U ≫ (crossProduct b (P.2.β U)).hom =
      (crossProduct (P.2.β U) b).hom ≫ F.obj U ◁ (P.2.β Z.1).hom
    have e := cross_mapCrossing F P (Z.2.β U)
    simp only [crossTests, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom] at e
    simp only [crossProduct, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.symm_hom, b]
    apply (cancel_epi (α_ P.1 (F.obj Z.1) (F.obj U)).inv).mp
    apply (cancel_mono (α_ (F.obj U) (F.obj Z.1) P.1).inv).mp
    simpa only [assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, comp_id] using e.symm)

/-- The inverse relative crossing makes the push functor central. -/
def pushBraiding (Z : Center D) : HalfBraiding ((push F).obj Z) where
  β P := (pushExchange F Z P).symm
  naturality {P Q} f := by
    apply Hom.ext
    change F.obj Z.1 ◁ f.f ≫ (Q.2.β Z.1).inv = (P.2.β Z.1).inv ≫ f.f ▷ F.obj Z.1
    rw [Iso.eq_inv_comp, ← assoc, ← f.comm, assoc, Iso.hom_inv_id, comp_id]
  monoidal P Q := by
    apply Hom.ext
    change (crossProduct (P.2.β Z.1) (Q.2.β Z.1)).inv =
      (crossTests (P.2.β Z.1).symm (Q.2.β Z.1).symm).hom
    simp [crossProduct, crossTests]

theorem pushBraiding_map {X Y : Center D} (f : X ⟶ Y) (P : RelativeCenter F) :
    (push F).map f ▷ P ≫ ((pushBraiding F Y).β P).hom =
      ((pushBraiding F X).β P).hom ≫ P ◁ (push F).map f := by
  apply Hom.ext
  change F.map f.f ▷ P.1 ≫ (P.2.β Y.1).inv = (P.2.β X.1).inv ≫ P.1 ◁ F.map f.f
  rw [Iso.eq_inv_comp, ← assoc, ← P.2.naturality, assoc, Iso.hom_inv_id, comp_id]

/-- The central lift of the source action. -/
def pushLift : Center D ⥤ Center (RelativeCenter F) :=
  Center.liftFunctor (push F) (pushBraiding F) (pushBraiding_map F)

instance : (pushLift F).Monoidal := by
  refine Center.liftFunctorMonoidal (push F) (pushBraiding F) (pushBraiding_map F) ?_ ?_
  · intro P
    apply Hom.ext
    change ε F ▷ P.1 ≫ (P.2.β (𝟙_ D)).inv =
      ((λ_ P.1).hom ≫ (ρ_ P.1).inv) ≫ P.1 ◁ ε F
    apply (cancel_epi (η F ▷ P.1)).mp
    rw [← comp_whiskerRight_assoc, η_ε, id_whiskerRight, id_comp]
    apply (cancel_epi (P.2.β (𝟙_ D)).hom).mp
    rw [Iso.hom_inv_id, ← assoc, P.2.unit]
    simp
  · intro Z W P
    apply Hom.ext
    change μ F Z.1 W.1 ▷ P.1 ≫ (P.2.β (Z.1 ⊗ W.1)).inv =
      (crossProduct (P.2.β Z.1).symm (P.2.β W.1).symm).hom ≫ P.1 ◁ μ F Z.1 W.1
    erw [Iso.comp_inv_eq, assoc, P.2.monoidal]
    simp [crossProduct]

/-- The underlying functor is the usual push. -/
theorem pushLift_forget : pushLift F ⋙ Center.forget _ = push F := rfl

/-- The target and source center actions commute in the braided sense. -/
theorem centralLift_centralizes_pushLift (X : Center C) (Y : Center D) :
    Centralizes ((centralLift F).obj X) ((pushLift F).obj Y) := by
  apply Center.ext
  apply Hom.ext
  exact (X.2.β (F.obj Y.1)).hom_inv_id

/-- The lifted functor is braided for the reverse braiding on the source. -/
@[instance_reducible] def pushLiftBraided :
    letI := reverseBraiding (Center D)
    (pushLift F).Braided := by
  letI := reverseBraiding (Center D)
  refine { (inferInstance : (pushLift F).Monoidal) with braided := ?_ }
  intro X Y
  apply Center.ext
  apply Hom.ext
  change μ F X.1 Y.1 ≫ F.map (Center.braiding Y X).inv.f =
    (mapCrossing F (Y.2.β X.1)).inv ≫ μ F Y.1 X.1
  have h : (Center.braiding Y X).inv.f = (Y.2.β X.1).inv := by
    apply (cancel_epi (Y.2.β X.1).hom).mp
    rw [Iso.hom_inv_id]
    exact congrArg Center.Hom.f (Center.braiding Y X).hom_inv_id
  rw [h]
  simp [mapCrossing]

end CatLib.RelativeCenter
