/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:10:43 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.QuarterCover

/-! # Tensor products, duals and the tautological pivot on the order-four cover

The balanced comparison need not itself preserve tensor products. Its square
does, so the *square* of the phase is multiplicative. This suffices both for
closure under tensor products and for the grading into even and odd lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuarterCover
open CategoryTheory MonoidalCategory FusionCenter
open BalancedCover (comparison)
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "j" => comparison (C := C)
local notation "F" => doubleDual C
local notation "δ" => SphericalCover.fourthSquare (j)

/-- Squaring the phase compares the lift square with the canonical fourth dual. -/
theorem phase_sq {X : C} (φ : X ≅ (F).obj X) :
    (phase φ ≫ phase φ) ≫ (δ).hom.app X = φ.hom ≫ (F).map φ.hom := by
  have nat : phase φ ≫ (j).hom.app X = (j).hom.app X ≫ (F).map (phase φ) :=
    (j).hom.naturality (phase φ)
  rw [SphericalCover.fourthSquare_hom, Category.assoc, ← Category.assoc (phase φ) ((j).hom.app X),
    nat, Category.assoc ((j).hom.app X), ← Functor.map_comp, phase_lift, ← Category.assoc,
    phase_lift]

/-- The phase square on a tensor product is the tensor of the phase squares. -/
theorem phase_tensor_sq (A B : Cover C) :
    let t := (pair A ⊗ pair B).lift
    phase t ≫ phase t = (phase A.lift ≫ phase A.lift) ⊗ₘ (phase B.lift ≫ phase B.lift) := by
  intro t
  apply (cancel_mono ((δ).hom.app (A.obj ⊗ B.obj))).mp
  erw [phase_sq t, BalancedCover.fourthDual_monoidal A.obj B.obj, ← Category.assoc _ (_ ⊗ₘ _),
    tensorHom_comp_tensorHom, phase_sq, phase_sq]
  change ((A.lift.hom ⊗ₘ B.lift.hom) ≫ (doubleDualTensor A.obj B.obj).hom) ≫
    (F).map ((A.lift.hom ⊗ₘ B.lift.hom) ≫ (doubleDualTensor A.obj B.obj).hom) = _
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (doubleDualTensor A.obj B.obj).hom,
    ← doubleDualTensor_natural, Category.assoc, ← Category.assoc (A.lift.hom ⊗ₘ B.lift.hom),
    tensorHom_comp_tensorHom]

/-- The tensor product is inherited from pivotal pairs. -/
def tensorObj (A B : Cover C) : Cover C where
  obj := A.obj ⊗ B.obj
  lift := (pair A ⊗ pair B).lift
  order := by
    rw [phase_tensor_sq, tensorHom_comp_tensorHom, A.order, B.order, id_tensorHom, whiskerLeft_id]

/-- The tensor unit carries the structural double-dual comparison. -/
def unit (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    Cover C where
  obj := 𝟙_ C
  lift := doubleDualUnit
  order := by
    have h : phase (doubleDualUnit (C := C)) = 𝟙 (𝟙_ C) := by
      rw [phase, ← BalancedCover.comparison_unit, Iso.hom_inv_id_app]
      rfl
    simp [h]

variable (C)

@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (Cover C) where
  tensorObj := tensorObj
  whiskerLeft A _ _ g := pair A ◁ g
  whiskerRight f B := PivotalPair.whiskerLiftRight f (pair B)
  tensorHom f g := PivotalPair.tensorMap f g
  tensorUnit := unit C
  associator A B D := isoMk (α_ A.obj B.obj D.obj) (Pairings.lift_associator A.lift B.lift D.lift)
  leftUnitor A := isoMk (λ_ A.obj) (Pairings.lift_left_unitor A.lift)
  rightUnitor A := isoMk (ρ_ A.obj) (Pairings.lift_right_unitor A.lift)

/-- The structural maps forget to identities in the base category. -/
def inducingData :
    letI := monoidalStruct C
    Monoidal.InducingFunctorData (forget C) := by
  letI := monoidalStruct C
  exact {
    μIso := fun _ _ => Iso.refl _
    εIso := Iso.refl _
    whiskerLeft_eq := fun A {B B'} f => by
      change A.obj ◁ f.1 = 𝟙 _ ≫ A.obj ◁ f.1 ≫ 𝟙 _
      simp
    whiskerRight_eq := fun {A A'} f B => by
      change f.1 ▷ B.obj = 𝟙 _ ≫ f.1 ▷ B.obj ≫ 𝟙 _
      simp
    tensorHom_eq := fun {_ _ _ _} f g => by
      simp
      change (f.1 ⊗ₘ g.1) = 𝟙 _ ≫ (f.1 ⊗ₘ g.1)
      simp
    associator_eq := fun A B D => by
      simp
      change (α_ A.obj B.obj D.obj).hom =
        𝟙 _ ≫ 𝟙 (A.obj ⊗ B.obj) ▷ D.obj ≫ (α_ A.obj B.obj D.obj).hom
      simp
    leftUnitor_eq := fun A => by
      simp
      change (λ_ A.obj).hom = 𝟙 _ ≫ 𝟙 (𝟙_ C) ▷ A.obj ≫ (λ_ A.obj).hom
      simp
    rightUnitor_eq := fun A => by
      simp
      change (ρ_ A.obj).hom = 𝟙 _ ≫ A.obj ◁ 𝟙 (𝟙_ C) ≫ (ρ_ A.obj).hom
      simp }

instance : MonoidalCategory (Cover C) :=
  letI := monoidalStruct C
  Monoidal.induced (forget C) (inducingData C)

instance : (forget C).Monoidal :=
  letI := monoidalStruct C
  (Monoidal.fromInducedCoreMonoidal (forget C) (inducingData C)).toMonoidal

variable {C}

/-- The inverse phase also has fourth power one. -/
private theorem inverse_phase_order (A : Cover C) :
    let q := (j).hom.app A.obj ≫ A.lift.inv
    (q ≫ q) ≫ (q ≫ q) = 𝟙 A.obj := by
  intro q
  have inv : phase A.lift ≫ q = 𝟙 _ := by simp [q, phase]
  have e : (phase A.lift ≫ phase A.lift) ≫ (q ≫ q) = 𝟙 A.obj := by
    rw [Category.assoc, ← Category.assoc (phase A.lift) q, inv, Category.id_comp, inv]
  have h : q ≫ q = phase A.lift ≫ phase A.lift := by
    calc
      _ = ((phase A.lift ≫ phase A.lift) ≫ (phase A.lift ≫ phase A.lift)) ≫ (q ≫ q) := by
        rw [A.order, Category.id_comp]
      _ = _ := by rw [Category.assoc, e, Category.comp_id]
  rw [h, A.order]

/-- The inverse transpose is a lift of the dual object. -/
def dual (A : Cover C) : Cover C where
  obj := (A.objᘁ : C)
  lift := (dualIso A.lift).symm
  order := by
    let q := (j).hom.app A.obj ≫ A.lift.inv
    have h : phase (dualIso A.lift).symm = rightAdjointMate q := by
      apply (cancel_mono ((j).hom.app (A.objᘁ : C))).mp
      rw [phase_lift, BalancedCover.comparison_mate, ← comp_rightAdjointMate]
      simp [q, dualIso]
    rw [h, ← comp_rightAdjointMate, ← comp_rightAdjointMate, inverse_phase_order A]
    exact rightAdjointMate_id

instance pairing (A : Cover C) : ExactPairing A (dual A) where
  coevaluation' := ⟨η_ A.obj (A.objᘁ), lift_dual_cup A.lift⟩
  evaluation' := ⟨ε_ A.obj (A.objᘁ), lift_dual_cap A.lift⟩
  evaluation_coevaluation' := Subtype.ext (ExactPairing.evaluation_coevaluation A.obj (A.objᘁ))
  coevaluation_evaluation' := Subtype.ext (ExactPairing.coevaluation_evaluation A.obj (A.objᘁ))

@[instance_reducible] def rightRigid : RightRigidCategory (Cover C) where
  rightDual A := {rightDual := dual A, exact := pairing A}

attribute [local instance] rightRigid

/-- Each lift intertwines itself with its double dual. -/
def bidualIso (A : Cover C) : A ≅ (doubleDual (Cover C)).obj A := isoMk A.lift rfl

instance : RigidCategory (Cover C) where
  rightDual := (rightRigid (C := C)).rightDual
  leftDual A := {
    leftDual := dual A
    exact := @exactPairingCongrRight (Cover C) _ _ (dual A) A
      (dual (dual A)) (pairing (dual A)) (bidualIso A) }

/-- The pivot is given on each object by the chosen lift `φ : X ≅ Xᘁᘁ`. -/
def pivotal (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    PivotalStructure (Cover C) where
  iso := NatIso.ofComponents bidualIso fun f => Subtype.ext f.2
  tensor _ _ := Subtype.ext rfl

end CatLib.QuarterCover
