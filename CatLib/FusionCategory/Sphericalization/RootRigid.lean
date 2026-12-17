/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:01:54 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootCover
public import CatLib.FusionCategory.Sphericalization.QuarterRigid

/-! # Tensor products, duals and the tautological pivot on the cyclic root cover

The balanced comparison need not itself preserve tensor products. Its square
does, so the *square* of the phase is multiplicative. This suffices both for
closure under tensor products and for the grading by the squared phase.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover
open CategoryTheory MonoidalCategory FusionCenter
open QuarterCover (phase phase_lift phase_sq)
open BalancedCover (comparison)
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]
local notation "j" => comparison (C := C)
local notation "F" => doubleDual C
local notation "δ" => SphericalCover.fourthSquare (j)

/-- The phase square on a tensor product is the tensor of the phase squares. -/
theorem phase_tensor_sq (A B : Cover C N) :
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
def tensorObj (A B : Cover C N) : Cover C N where
  obj := A.obj ⊗ B.obj
  lift := (pair A ⊗ pair B).lift
  order := by
    rw [pow_mul, pow_two]
    change End.of (phase (pair A ⊗ pair B).lift ≫ phase (pair A ⊗ pair B).lift) ^ N = 1
    rw [phase_tensor_sq]
    let a := End.of (phase A.lift)
    let b := End.of (phase B.lift)
    have e (k : ℕ) :
        (End.of ((a ^ 2).asHom ⊗ₘ (b ^ 2).asHom) ^ k).asHom =
          ((a ^ 2) ^ k).asHom ⊗ₘ ((b ^ 2) ^ k).asHom := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ' (a ^ 2), pow_succ' (b ^ 2), End.mul_asHom, ih,
          End.mul_asHom, End.mul_asHom, tensorHom_comp_tensorHom]
    apply End.ext
    rw [← show (a ^ 2).asHom = phase A.lift ≫ phase A.lift by rw [pow_two]; rfl,
      ← show (b ^ 2).asHom = phase B.lift ≫ phase B.lift by rw [pow_two]; rfl, e]
    rw [← pow_mul, ← pow_mul, show a ^ (2 * N) = 1 from A.order,
      show b ^ (2 * N) = 1 from B.order]
    simp
    rfl

/-- The tensor unit carries the structural double-dual comparison. -/
def unit (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (N : ℕ) [NeZero N] :
    Cover C N where
  obj := 𝟙_ C
  lift := doubleDualUnit
  order := by
    have h : phase (doubleDualUnit (C := C)) = 𝟙 (𝟙_ C) := by
      rw [phase, ← BalancedCover.comparison_unit, Iso.hom_inv_id_app]
      rfl
    rw [h]
    exact one_pow _

variable (C N)

@[instance_reducible] def monoidalStruct : MonoidalCategoryStruct (Cover C N) where
  tensorObj := tensorObj
  whiskerLeft A _ _ g := pair A ◁ g
  whiskerRight f B := PivotalPair.whiskerLiftRight f (pair B)
  tensorHom f g := PivotalPair.tensorMap f g
  tensorUnit := unit C N
  associator A B D := isoMk (α_ A.obj B.obj D.obj) (Pairings.lift_associator A.lift B.lift D.lift)
  leftUnitor A := isoMk (λ_ A.obj) (Pairings.lift_left_unitor A.lift)
  rightUnitor A := isoMk (ρ_ A.obj) (Pairings.lift_right_unitor A.lift)

/-- The structural maps forget to identities in the base category. -/
def inducingData :
    letI := monoidalStruct C N
    Monoidal.InducingFunctorData (forget C N) := by
  letI := monoidalStruct C N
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

instance : MonoidalCategory (Cover C N) :=
  letI := monoidalStruct C N
  Monoidal.induced (forget C N) (inducingData C N)

instance : (forget C N).Monoidal :=
  letI := monoidalStruct C N
  (Monoidal.fromInducedCoreMonoidal (forget C N) (inducingData C N)).toMonoidal

variable {C N}

/-- The inverse phase has order dividing `2N`. -/
private theorem inverse_phase_order (A : Cover C N) :
    let q : A.obj ⟶ A.obj := (j).hom.app A.obj ≫ A.lift.inv
    End.of q ^ (2 * N) = 1 := by
  intro q
  have inv : End.of q * End.of (phase A.lift) = 1 :=
    End.ext (by simp [phase, q])
  have h : Commute (End.of q) (End.of (phase A.lift)) := by
    change _ * _ = _ * _
    rw [inv]
    exact End.ext (by simp [phase, q])
  have e := h.mul_pow (2 * N)
  rw [inv, one_pow, A.order, mul_one] at e
  exact e.symm

/-- The inverse transpose is a lift of the dual object. -/
def dual (A : Cover C N) : Cover C N where
  obj := (A.objᘁ : C)
  lift := (dualIso A.lift).symm
  order := by
    let q : A.obj ⟶ A.obj := (j).hom.app A.obj ≫ A.lift.inv
    have h : phase (dualIso A.lift).symm = rightAdjointMate q := by
      apply (cancel_mono ((j).hom.app (A.objᘁ : C))).mp
      rw [phase_lift, BalancedCover.comparison_mate, ← comp_rightAdjointMate]
      simp [q, dualIso]
    have e (k : ℕ) : (End.of (rightAdjointMate q) ^ k).asHom =
        rightAdjointMate (End.of q ^ k).asHom := by
      induction k with
      | zero => exact rightAdjointMate_id.symm
      | succ k ih =>
        rw [pow_succ, pow_succ' (End.of q), End.mul_asHom, End.mul_asHom,
          ih]
        exact comp_rightAdjointMate.symm
    rw [h]
    apply End.ext
    rw [e, show End.of q ^ (2 * N) = 1 from inverse_phase_order A]
    exact rightAdjointMate_id

instance pairing (A : Cover C N) : ExactPairing A (dual A) where
  coevaluation' := ⟨η_ A.obj (A.objᘁ), lift_dual_cup A.lift⟩
  evaluation' := ⟨ε_ A.obj (A.objᘁ), lift_dual_cap A.lift⟩
  evaluation_coevaluation' := Subtype.ext (ExactPairing.evaluation_coevaluation A.obj (A.objᘁ))
  coevaluation_evaluation' := Subtype.ext (ExactPairing.coevaluation_evaluation A.obj (A.objᘁ))

@[instance_reducible] def rightRigid : RightRigidCategory (Cover C N) where
  rightDual A := {rightDual := dual A, exact := pairing A}

attribute [local instance] rightRigid

/-- Each lift intertwines itself with its double dual. -/
def bidualIso (A : Cover C N) : A ≅ (doubleDual (Cover C N)).obj A := isoMk A.lift rfl

instance : RigidCategory (Cover C N) where
  rightDual := (rightRigid (C := C) (N := N)).rightDual
  leftDual A := {
    leftDual := dual A
    exact := @exactPairingCongrRight (Cover C N) _ _ (dual A) A
      (dual (dual A)) (pairing (dual A)) (bidualIso A) }

/-- The pivot is given on each object by the chosen lift `φ : X ≅ Xᘁᘁ`. -/
def pivotal (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (N : ℕ) [NeZero N] :
    PivotalStructure (Cover C N) where
  iso := NatIso.ofComponents bidualIso fun f => Subtype.ext f.2
  tensor _ _ := Subtype.ext rfl

end CatLib.RootCover
