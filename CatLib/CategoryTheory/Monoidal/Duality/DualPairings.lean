/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Pivotal

/-! # Double-dual comparisons for evaluation and coevaluation -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

section Mates

variable (X D B : C) [ExactPairing X D] [ExactPairing D B]

/-- With the tensor and unit pairings, turning a coevaluation around gives the
evaluation of the dual object. -/
theorem tensorPairing_cupMate :
    @rightAdjointMate C _ _ (𝟙_ C) (X ⊗ D) (hasRightDualUnit (C := C))
      ({ rightDual := B ⊗ D, exact := ExactPairing.tensor } : HasRightDual (X ⊗ D)) (η_ X D) = ε_ D B := by
  let q : HasRightDual (X ⊗ D) := ({ rightDual := B ⊗ D, exact := ExactPairing.tensor } : HasRightDual (X ⊗ D))
  let a := @rightAdjointMate C _ _ (𝟙_ C) (X ⊗ D) (hasRightDualUnit (C := C)) q (η_ X D)
  have eq := @rightAdjointMate_comp_evaluation C _ _ (𝟙_ C) (X ⊗ D) (hasRightDualUnit (C := C)) q (η_ X D)
  change a ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = (B ⊗ D) ◁ η_ X D ≫ ε_ (X ⊗ D) (B ⊗ D) at eq
  rw [ExactPairing.tensor_evaluation] at eq
  change a = _
  calc
    a = (ρ_ (B ⊗ D)).inv ≫ (a ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom) := by monoidal
    _ = _ := by
      rw [eq]
      calc
        _ = 𝟙 _ ⊗≫ B ◁ (D ◁ η_ X D ⊗≫ ε_ X D ▷ D) ⊗≫ ε_ D B := by monoidal
        _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- With the same pairings, turning an evaluation around gives the coevaluation
of the dual object. -/
theorem tensorPairing_capMate :
    @rightAdjointMate C _ _ (D ⊗ X) (𝟙_ C)
      ({ rightDual := D ⊗ B, exact := ExactPairing.tensor } : HasRightDual (D ⊗ X)) (hasRightDualUnit (C := C)) (ε_ X D) = η_ D B := by
  let q : HasRightDual (D ⊗ X) := ({ rightDual := D ⊗ B, exact := ExactPairing.tensor } : HasRightDual (D ⊗ X))
  let a := @rightAdjointMate C _ _ (D ⊗ X) (𝟙_ C) q (hasRightDualUnit (C := C)) (ε_ X D)
  have eq := @coevaluation_comp_rightAdjointMate C _ _ (D ⊗ X) (𝟙_ C) q (hasRightDualUnit (C := C)) (ε_ X D)
  change (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ a = η_ (D ⊗ X) (D ⊗ B) ≫ ε_ X D ▷ (D ⊗ B) at eq
  rw [ExactPairing.tensor_coevaluation] at eq
  change a = _
  calc
    a = ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ a) ≫ (λ_ _).hom := by monoidal
    _ = _ := by
      rw [eq]
      calc
        _ = η_ D B ⊗≫ (D ◁ η_ X D ⊗≫ ε_ X D ▷ D) ▷ B ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Mates

section RightRigid

variable [RightRigidCategory C]

attribute [local instance 2000] RightRigidCategory.rightDual

/-- The comparison from the chosen right dual of the unit to its trivial dual. -/
def unitRightDual : (𝟙_ C)ᘁ ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit

/-- The unit comparison of the double-dual functor. -/
def doubleDualUnit : 𝟙_ C ≅ (doubleDual C).obj (𝟙_ C) :=
  (unitRightDual (C := C)).symm ≪≫ dualIso unitRightDual

/-- A self-duality determines a component of the double dual by taking its
inverse transpose. -/
def selfDualLift {X : C} (e : X ≅ Xᘁ) : X ≅ (doubleDual C).obj X :=
  e ≪≫ (dualIso e).symm

/-- The component and its contragredient are conjugate by the original
self-duality. -/
theorem selfDualLift_dual {X : C} (e : X ≅ Xᘁ) :
    e.hom ≫ (selfDualLift e).invᘁ = (selfDualLift e).hom ≫ (doubleDual C).map e.hom := by
  change e.hom ≫ (e.homᘁ ≫ e.inv)ᘁ = (e.hom ≫ e.invᘁ) ≫ (e.homᘁ)ᘁ
  rw [comp_rightAdjointMate, Category.assoc]

/-- Double duality carries the original cup to the double-dual cup using its
canonical unit and tensor comparisons. -/
theorem doubleDual_coevaluation (X : C) :
    (doubleDualUnit (C := C)).hom ≫ (doubleDual C).map (η_ X (Xᘁ)) =
      η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ) ≫ (doubleDualTensor X (Xᘁ : C)).hom := by
  let D := (Xᘁ : C)
  let B := (Dᘁ : C)
  let u := unitRightDual (C := C)
  let t := rightDualTensorIso X D
  let v := rightDualTensorIso B D
  have cup : (η_ X D)ᘁ ≫ u.hom = t.hom ≫ ε_ D B := by
    exact (rightMate_with_pairings (RightRigidCategory.rightDual _) hasRightDualUnit
      (RightRigidCategory.rightDual _) hasRightDualTensor (η_ X D)).trans
        (t.hom ≫= tensorPairing_cupMate X D B)
  have cap : (ε_ D B)ᘁ ≫ v.hom = u.hom ≫ η_ B (Bᘁ) := by
    exact (rightMate_with_pairings (RightRigidCategory.rightDual _) hasRightDualTensor
      (RightRigidCategory.rightDual _) hasRightDualUnit (ε_ D B)).trans
        (u.hom ≫= tensorPairing_capMate D B (Bᘁ : C))
  have h := congrArg rightAdjointMate cup
  simp only [comp_rightAdjointMate] at h
  change (u.inv ≫ u.homᘁ) ≫ ((η_ X D)ᘁ)ᘁ = η_ B (Bᘁ) ≫ v.inv ≫ t.homᘁ
  rw [Category.assoc, h, ← Category.assoc]
  have eq : u.inv ≫ (ε_ D B)ᘁ = η_ B (Bᘁ) ≫ v.inv := by
    apply (cancel_mono v.hom).mp
    simp [Category.assoc, cap]
  rw [eq, Category.assoc]

/-- The cup intertwines any lift with the inverse transpose lift on its dual. -/
theorem lift_dual_cup {X : C} (s : X ≅ (doubleDual C).obj X) :
    η_ X (Xᘁ) ≫ (s.hom ⊗ₘ s.invᘁ) ≫ (doubleDualTensor X (Xᘁ : C)).hom =
      (doubleDualUnit (C := C)).hom ≫ (doubleDual C).map (η_ X (Xᘁ)) := by
  rw [doubleDual_coevaluation, ← Category.assoc]
  apply congrArg (· ≫ _)
  rw [tensorHom_def', ← Category.assoc, coevaluation_comp_rightAdjointMate,
    Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  rfl

/-- Bending the second leg of the ordinary cup by a self-duality gives the cup
in the tensor square of the original object. -/
def selfDualCup {X : C} (e : X ≅ Xᘁ) : 𝟙_ C ⟶ X ⊗ X :=
  η_ X (Xᘁ) ≫ (𝟙 X ⊗ₘ e.inv)

/-- The canonical self-dual component gives the positive sign on the cup of
its tensor square in every right rigid category. -/
theorem selfDualCup_intertwines {X : C} (e : X ≅ Xᘁ) :
    selfDualCup e ≫ ((selfDualLift e).hom ⊗ₘ (selfDualLift e).hom) ≫ (doubleDualTensor X X).hom =
      (doubleDualUnit (C := C)).hom ≫ (doubleDual C).map (selfDualCup e) := by
  let F := doubleDual C
  let s := selfDualLift e
  have he : e.inv ≫ s.hom = s.invᘁ ≫ F.map e.inv := by
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, selfDualLift_dual, Category.assoc,
      ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  unfold selfDualCup
  rw [Functor.map_comp, ← Category.assoc (doubleDualUnit (C := C)).hom, ← lift_dual_cup s]
  simp only [Category.assoc]
  rw [← doubleDualTensor_natural (𝟙 X) e.inv, ← Category.assoc (𝟙 X ⊗ₘ e.inv),
    ← Category.assoc (s.hom ⊗ₘ s.invᘁ), tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, F.map_id, Category.comp_id, he]


/-- Closing the double-dual unit comparison gives the identity scalar. -/
theorem leftQuantumTrace_doubleDualUnit :
    leftQuantumTrace (doubleDualUnit (C := C)).hom = 1 := by
  let u := unitRightDual (C := C)
  let d := ((𝟙_ C)ᘁ : C)
  have cup : η_ (𝟙_ C) d ≫ (𝟙_ C) ◁ u.hom = (ρ_ (𝟙_ C)).inv :=
    rightDualIso_coevaluation (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have cap : u.inv ▷ (𝟙_ C) ≫ ε_ (𝟙_ C) d = (ρ_ (𝟙_ C)).hom :=
    rightDualIso_evaluation exactPairingUnit (RightRigidCategory.rightDual (𝟙_ C)).exact
  apply End.ext
  change η_ (𝟙_ C) d ≫ (u.inv ≫ u.homᘁ) ▷ d ≫ ε_ d (dᘁ) = 𝟙 _
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, ← Category.assoc, cup, cap, Iso.inv_hom_id]

/-- Transport of a self-duality along an isomorphism. -/
def transportSelfDuality {X Y : C} (u : X ≅ Y) (e : Y ≅ Yᘁ) : X ≅ Xᘁ :=
  u ≪≫ e ≪≫ dualIso u

theorem selfDualLift_transport {X Y : C} (u : X ≅ Y) (e : Y ≅ Yᘁ) :
    u.hom ≫ (selfDualLift e).hom =
      (selfDualLift (transportSelfDuality u e)).hom ≫ (doubleDual C).map u.hom := by
  change u.hom ≫ e.hom ≫ e.invᘁ =
    ((u.hom ≫ e.hom ≫ u.homᘁ) ≫ ((u.invᘁ ≫ e.inv) ≫ u.inv)ᘁ) ≫ (u.homᘁ)ᘁ
  simp only [comp_rightAdjointMate, Category.assoc]
  have hu : u.homᘁ ≫ u.invᘁ = 𝟙 _ := (dualIso u).hom_inv_id
  have huu : (u.invᘁ)ᘁ ≫ (u.homᘁ)ᘁ = 𝟙 _ := (doubleDual C).mapIso u |>.inv_hom_id
  rw [← Category.assoc (u.homᘁ), hu, Category.id_comp, huu, Category.comp_id]

end RightRigid

end CatLib.FusionCenter
