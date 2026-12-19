/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:16:01 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.FunctionalRotation
public import CatLib.TensorCategory.Center.FreeCoefficients

/-! # Double duals of the free central coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Centralizer
open FusionCenter FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.Monoidal TransportSquare
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] rightMonoidal
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
local notation "D" => doubleDual C
attribute [local instance] centerRigid
variable (Q : Centralizer (𝟭 C))
set_option quotPrecheck false
local notation "Z" => Q.free.obj (𝟙_ C)
set_option backward.isDefEq.respectTransparency false

def freePair : PivotalPair C :=
  image (Center.forget C) (induce Q.adjunction (𝟙_ (PivotalPair C)))

local notation "F" => Q.freePair

theorem freeUnit : Commutes (εIso (D)) (F).lift (Q.adjunction.unit.app (𝟙_ C))
    (Q.adjunction.unit.app (𝟙_ C)) := by
  let W := induce Q.adjunction (𝟙_ (PivotalPair C))
  let g := induceEquiv Q.adjunction (𝟙_ (PivotalPair C)) W (𝟙 W)
  have e : g.1 = Q.adjunction.unit.app (𝟙_ C) := by
    change _ ≫ (Center.forget C).map (𝟙 W.obj) = _
    rw [CategoryTheory.Functor.map_id,comp_id]
    rfl
  have h := g.2
  rw [e] at h
  rw [rightUnitIso]
  exact h

variable {S T : C}

theorem freeCrossing (x : S ≅ (D).obj T) :
    Commutes (pair (F).lift x) (pair x (F).lift) ((Z).2.β T).hom ((Z).2.β S).hom := by
  have h := image_crosses (induce Q.adjunction (𝟙_ (PivotalPair C))) T
  change (F).lift.hom ▷ (D).obj T ≫ (doubleDualTensor (F).obj T).hom ≫ (D).map ((Z).2.β T).hom =
    ((Z).2.β ((D).obj T)).hom ≫ (D).obj T ◁ (F).lift.hom ≫ (doubleDualTensor T (F).obj).hom at h
  change ((Z).2.β S).hom ≫ (x.hom ⊗ₘ (F).lift.hom) ≫ (doubleDualTensor T (F).obj).hom =
    (((F).lift.hom ⊗ₘ x.hom) ≫ (doubleDualTensor (F).obj T).hom) ≫ (D).map ((Z).2.β T).hom
  erw [MonoidalCategory.tensorHom_def,tensorHom_def' (F).lift.hom,assoc,assoc,assoc,h,
    (Z).2.naturality_assoc]

theorem coefficient_square (x : S ≅ (D).obj T) :
    Commutes x (pair x (F).lift) (Q.coefficient.part.app T) (Q.coefficient.part.app S) := by
  rw [coefficient_app,coefficient_app]
  exact (leftUnit x).inverse.comp ((Q.freeUnit.right x).comp (Q.freeCrossing x))

def doubleArgs : ∀ {m}, Arguments C m → Arguments C m
  | 0, X => (D).obj X
  | _+1, w => ((D).obj w.1,doubleArgs w.2)

def argsIso : ∀ {m} (w : Arguments C m), (product C m).obj (doubleArgs w) ≅
    (D).obj ((product C m).obj w)
  | 0, _ => Iso.refl _
  | _+1, w => pair (Iso.refl ((D).obj w.1)) (argsIso w.2)

def coeffLift : ∀ m, (Q.coefficients m).obj ≅ (D).obj (Q.coefficients m).obj
  | 0 => (F).lift
  | m+1 => pair (coeffLift m) (F).lift

theorem word_square (m : ℕ) :
    Commutes (Q.coeffLift m) (wordLift (F) (m+1)) (Q.word m).hom (Q.word m).hom := by
  induction m with
  | zero =>
    have h := (rightUnit (F).lift).inverse
    rw [rightUnitIso] at h
    exact h
  | succ m ih =>
    have h := (appendPair (F) (m+1)).hom.2
    rw [appendPair_hom] at h
    exact (ih.right (F).lift).comp h

theorem coefficients_square {m : ℕ} (w : Arguments C m) :
    Commutes (argsIso w) (pair (argsIso w) (Q.coeffLift m))
      ((Q.coefficients m).part.app w) ((Q.coefficients m).part.app (doubleArgs w)) := by
  induction m with
  | zero => exact Q.coefficient_square (argsIso w)
  | succ m ih =>
    let x := Iso.refl ((D).obj w.1)
    let y := argsIso w.2
    let j := (F).lift
    let z := Q.coeffLift m
    have h := (Q.coefficient_square (pair x y)).comp ((associate x y j).comp
      (((((ih w.2).right j).comp (associate y z j)).left x).comp
        (associate x y (pair z j)).inverse))
    have b := Q.coefficients_cons m w.1 w.2
    have c := Q.coefficients_cons m ((D).obj w.1) (doubleArgs w.2)
    erw [b,c]
    exact h


variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Shimizu (6.12) on the free central object, with tensor constraints. -/
theorem phi_turn {m : ℕ} (w : Arguments C m) (f : tensorPowerObject (F).obj (m+1) ⟶ 𝟙_ C) :
    (Q.phi k m (((barStep (F) k m).toLinearMap ^ (m+1)) f)).app (doubleArgs w) ≫
      (argsIso w).hom = (argsIso w).hom ≫ (D).map ((Q.phi k m f).app w) := by
  rw [phi_app,phi_app]
  exact (Q.coefficients_square w).comp
    ((((Q.word_square m).comp (barStep_full (F) k m f)).left (argsIso w)).comp
      (rightUnit (argsIso w)))

/-- The rotation on endomorphisms defined via (6.10). -/
def rotation (m : ℕ) :
    (product C m ⟶ product C m) ≃ₗ[k] (product C m ⟶ product C m) :=
  (Q.phi k m).symm.trans ((barStep (F) k m).trans (Q.phi k m))

theorem rotation_pow (m r : ℕ) (f : tensorPowerObject (F).obj (m+1) ⟶ 𝟙_ C) :
    ((Q.rotation k m).toLinearMap ^ r) (Q.phi k m f) =
      Q.phi k m (((barStep (F) k m).toLinearMap ^ r) f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    simp only [rotation,LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl

/-- Proposition 6.6. A full turn takes the double dual of the component. -/
theorem rotation_full {m : ℕ} (w : Arguments C m) (t : product C m ⟶ product C m) :
    (((Q.rotation k m).toLinearMap ^ (m+1)) t).app (doubleArgs w) ≫ (argsIso w).hom =
      (argsIso w).hom ≫ (D).map (t.app w) := by
  obtain ⟨f,rfl⟩ := (Q.phi k m).surjective t
  rw [rotation_pow]
  exact Q.phi_turn k w f

end CatLib.HopfDouble.Centralizer
