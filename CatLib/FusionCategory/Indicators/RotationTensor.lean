/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:25:19 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PivotalCover

/-! # Rotation of a tensor product of pivotal objects -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem rotate_with {X Y : C} (P : Pairings X) (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotate k ⟨X, P.liftIso⟩ Y f =
      rotateFormWith P.backward.coevaluation' P.forward.evaluation' f := by
  let := P.forward
  let e := tensorLeftHomEquiv (𝟙_ C) X P.dual Y
  let g := (ρ_ _).inv ≫ e.symm f
  have eq : f = η_ X P.dual ≫ X ◁ g := by
    apply e.symm.injective
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
    exact (Iso.hom_inv_id_assoc _ _).symm
  calc
    _ = P.backward.coevaluation' ≫ g ▷ X := by
      conv_lhs => rw [eq]
      exact rotate_pairings k P g
    _ = _ := by
      change P.backward.coevaluation' ≫ ((ρ_ P.dual).inv ≫ P.dual ◁ f ≫
        (α_ P.dual X Y).inv ≫ P.forward.evaluation' ▷ Y ≫ (λ_ Y).hom) ▷ X = _
      unfold rotateFormWith
      monoidal

/-- Moving a pair around a cut factors as two single moves. The input
can be any invariant tensor in the underlying category. -/
theorem rotate_tensor (V W : PivotalPair C) {Z : C} (f : 𝟙_ C ⟶ V.obj ⊗ (W.obj ⊗ Z)) :
    rotate k W (Z ⊗ V.obj) (rotate k V (W.obj ⊗ Z) f ≫ (α_ _ _ _).hom) ≫
      (α_ Z V.obj W.obj).hom = rotate k (V ⊗ W) Z (f ≫ (α_ _ _ _).inv) := by
  let P := Pairings.ofLift V.lift
  let Q := Pairings.ofLift W.lift
  have a := rotate_with k P f
  have b := rotate_with k Q (rotate k V (W.obj ⊗ Z) f ≫ (α_ _ _ _).hom)
  have c := rotate_with k (P.tensor Q) (f ≫ (α_ _ _ _).inv)
  rw [Pairings.liftIso_tensor,Pairings.liftIso_ofLift,Pairings.liftIso_ofLift] at c
  rw [Pairings.liftIso_ofLift] at b a
  erw [b, a, c]
  change _ = rotateFormWith
    (Q.backward.coevaluation' ⊗≫ (Q.dual ◁ P.backward.coevaluation') ▷ W.obj ⊗≫
      𝟙 ((Q.dual ⊗ P.dual) ⊗ (V.obj ⊗ W.obj)))
    (𝟙 _ ⊗≫ Q.dual ◁ (P.forward.evaluation' ▷ W.obj) ⊗≫ Q.forward.evaluation') _
  unfold rotateFormWith
  monoidal

theorem rotate_move (V W : PivotalPair C) {Y : C} (h : V.obj ⟶ W.obj)
    (f : 𝟙_ C ⟶ V.obj ⊗ Y) :
    rotate k W Y (f ≫ h ▷ Y) = rotate k V Y f ≫
      Y ◁ (V.lift.hom ≫ (doubleDual C).map h ≫ W.lift.inv) := by
  obtain ⟨g,rfl⟩ := exists_cup f
  rw [assoc,whisker_exchange,← assoc,← coevaluation_comp_rightAdjointMate,assoc,
    ← whiskerLeft_comp,rotate_cup,rotate_cup,comp_whiskerRight]
  simp only [assoc]
  rw [whisker_exchange_assoc,← assoc,← coevaluation_comp_rightAdjointMate,assoc,
    ← whiskerLeft_comp_assoc,← whisker_exchange g,← whiskerLeft_comp_assoc,
    Iso.inv_hom_id_assoc]
  rfl

/-- The change in an invariant after its entire output passes the cut. -/
theorem rotate_end (V : PivotalPair C) (f : 𝟙_ C ⟶ V.obj) :
    rotate k V (𝟙_ C) (f ≫ (ρ_ V.obj).inv) ≫ (λ_ V.obj).hom =
      doubleDualUnit.hom ≫ (doubleDual C).map f ≫ V.lift.inv := by
  let U := 𝟙_ (PivotalPair C)
  have u : rotate k U (𝟙_ C) (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by
    have e := rotate_with k (Pairings.unit (C := C)) (ρ_ (𝟙_ C)).inv
    rw [show (Pairings.unit (C := C)).liftIso = doubleDualUnit by exact Iso.ext rfl] at e
    refine e.trans ?_
    change rotateFormWith (ρ_ (𝟙_ C)).inv (ρ_ (𝟙_ C)).hom _ = _
    unfold rotateFormWith
    monoidal
  rw [rightUnitor_inv_naturality]
  erw [rotate_move k U V f, u,assoc,leftUnitor_naturality,
    Iso.inv_hom_id_assoc]
  rfl

end CatLib.FusionCenter.PivotalPair
