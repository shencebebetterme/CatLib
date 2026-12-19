/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:46:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.AdjointTensors
public import CatLib.CategoryTheory.Monoidal.TransportSquare
public import CatLib.FusionCategory.Indicators.AdjointAction

/-! # Evaluation commutes with simultaneous double duals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
open Radford
attribute [local instance] centerRigid
open CentralEnd CentralEnd.Strands TransportSquare
variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (P : Presentation C)
local notation "B" => I.obj (𝟙_ C)
local notation "A" => adjoint a
local notation "D" => doubleDual C
@[instance_reducible, local instance] def rightMonoidal : (doubleDual C).Monoidal :=
  rightCoherent.monoidal doubleDualUnit
set_option backward.isDefEq.respectTransparency false

theorem rightUnitIso : εIso (D) = doubleDualUnit := by
  apply Iso.ext
  change ε (D) = _
  rw [rightCoherent.monoidal_ε,right_unit_eq]

variable {T S : C}

theorem crossing_square (x : S ≅ (D).obj T) :
    Commutes (pair (A).lift x) (pair x (A).lift) ((B).2.β T).hom ((B).2.β S).hom := by
  have h := image_crosses (coinduce a (𝟙_ (PivotalPair C))) T
  change (A).lift.hom ▷ (D).obj T ≫ (doubleDualTensor (A).obj T).hom ≫ (D).map ((B).2.β T).hom =
    ((B).2.β ((D).obj T)).hom ≫ (D).obj T ◁ (A).lift.hom ≫ (doubleDualTensor T (A).obj).hom at h
  change ((B).2.β S).hom ≫ (x.hom ⊗ₘ (A).lift.hom) ≫ (doubleDualTensor T (A).obj).hom =
    (((A).lift.hom ⊗ₘ x.hom) ≫ (doubleDualTensor (A).obj T).hom) ≫ (D).map ((B).2.β T).hom
  erw [MonoidalCategory.tensorHom_def,tensorHom_def' (A).lift.hom,assoc,assoc,assoc,h,
    (B).2.naturality_assoc]

theorem evaluation_square (x : S ≅ (D).obj T) :
    Commutes (pair (A).lift x) x (Strands.evaluation a T) (Strands.evaluation a S) := by
  have e : Commutes (A).lift (εIso (D)) (a.counit.app (𝟙_ C)) (a.counit.app (𝟙_ C)) := by
    have h := (adjointCounit a).2
    have q : (adjointCounit a).1 = a.counit.app (𝟙_ C) := id_comp _
    rw [q] at h
    rw [rightUnitIso]
    exact h
  exact (crossing_square a x).comp ((e.left x).comp (rightUnit x))

theorem slide_square {U V : C} (x : S ≅ (D).obj T) (y : V ≅ (D).obj U) :
    Commutes (pair (pair (A).lift x) y) (pair x y) (slide a T U) (slide a S V) :=
  ((crossing_square a x).right y).comp
    ((associate x (A).lift y).comp ((evaluation_square a y).left x))

def dualTuple : ∀ {m}, Tuple C m → Tuple C m
  | 0, X => (D).obj X
  | _+1, w => (dualTuple w.1,(D).obj w.2)

def tupleIso : ∀ {m} (w : Tuple C m), (Strands.product C m).obj (dualTuple w) ≅
    (D).obj ((Strands.product C m).obj w)
  | 0, _ => Iso.refl _
  | _+1, w => pair (tupleIso w.1) (Iso.refl ((D).obj w.2))

/-- Evaluation at a tuple is compatible with applying the double dual to
every independent tensor argument. No choice of pivots on the arguments is made. -/
theorem action_square {m : ℕ} (w : Tuple C m) :
    Commutes (pair (wordLift (A) (m+1)) (tupleIso w)) (tupleIso w)
      ((Strands.action a P m).ev w) ((Strands.action a P m).ev (dualTuple w)) := by
  induction m with
  | zero =>
    have h := ((rightUnit (A).lift).right (tupleIso w)).comp (evaluation_square a (tupleIso w))
    rw [rightUnitIso] at h
    exact h
  | succ m ih =>
    let x := tupleIso w.1
    let y := Iso.refl ((D).obj w.2)
    let j := wordLift (A) (m+1)
    exact (associate (pair (A).lift j) x y).inverse.comp
      ((((associate (A).lift j x).comp ((ih w.1).left (A).lift)).right y).comp
        (slide_square a x y))

end CatLib.FusionCenter.PivotalPair
