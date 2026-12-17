/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:26:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.FrobeniusCoalgebra
public import CatLib.TensorCategory.Module.DualLeftModule
public import CatLib.TensorCategory.Module.RegularAlgebraModule
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Frobenius algebras from self-duality of the regular module (EGNO 7.20)

A right module isomorphism from the dual of the left regular module to the
right regular module transports evaluation to a perfect pairing on the
algebra. Right linearity identifies the pairing with multiplication followed
by the functional dual to the algebra unit. No pivotal structure is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] (A : C) [MonObj A] [HasRightDual A]
local notation "D" => (Aᘁ : C)
variable (φ : RightModules.dualRegular A ≅ RightModules.regular A)

/-- View (7.66) in the ambient monoidal category. -/
def regularIso : D ≅ A := (rightModuleMonad A).forget.mapIso φ

/-- Transport the perfect pairing of the algebra with its dual. -/
@[instance_reducible] def regularPairing : ExactPairing A A :=
  exactPairingCongrRight (regularIso A φ).symm

/-- Equation (7.68), the dual of the unit precomposed with φ⁻¹. -/
def regularCounit : A ⟶ 𝟙_ C :=
  (regularIso A φ).inv ≫ (η[A])ᘁ

/-- Right linearity makes the transported evaluation an associative form. -/
theorem regularPairing_eval :
    letI := regularPairing A φ
    ε_ A A = μ[A] ≫ regularCounit A φ := by
  let := ModObj.regular A
  let i := (regularIso A φ).inv
  have h : i ▷ A ≫ RightModules.rightDualAction A A = μ[A] ≫ i :=
    RightModules.hom_comm A φ.inv
  change i ▷ A ≫ ε_ A D = μ[A] ≫ i ≫ (η[A])ᘁ
  rw [← Category.assoc, ← h, Category.assoc]
  congr 1
  have mate : (η[A])ᘁ ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = D ◁ η[A] ≫ ε_ A D :=
    rightAdjointMate_comp_evaluation η[A]
  have unit : (ρ_ D).hom ≫ (η[A])ᘁ = D ◁ η[A] ≫ ε_ A D :=
    (rightUnitor_naturality (rightAdjointMate η[A])).symm.trans mate
  apply (cancel_epi (ρ_ (D ⊗ A)).hom).mp
  rw [← rightUnitor_naturality_assoc, unit,
    ← whisker_exchange_assoc, RightModules.rightDualAction_eval,
    associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  change _ = _ ≫ D ◁ (A ◁ η[A] ≫ μ[A]) ≫ ε_ A D
  rw [MonObj.mul_one]
  monoidal

/-- The counital coassociative coalgebra determined by (7.66). -/
@[instance_reducible] def ofRegularIso : ComonObj A :=
  letI := regularPairing A φ
  comonObj (regularCounit A φ) (regularPairing_eval A φ)

/-- Both Frobenius equations for the specified coalgebra. -/
theorem isFrobenius_ofRegularIso :
    letI := ofRegularIso A φ
    IsFrobeniusAlgebraObject A := by
  let := regularPairing A φ
  exact isFrobenius (regularCounit A φ) (regularPairing_eval A φ)

/-- The counit of this coalgebra is precisely (7.68). -/
theorem ofRegularIso_counit :
    letI := ofRegularIso A φ
    ComonObj.counit (X := A) = (regularIso A φ).inv ≫ (η[A])ᘁ := rfl

/-- The dual of multiplication, with the tensor product duality in reverse order. -/
def dualMul : D ⟶ D ⊗ D :=
  @rightAdjointMate C _ _ (A ⊗ A) A hasRightDualTensor _ μ[A]

/-- Evaluation of the two dual outputs of the comultiplication applies
the two contractions in turn. -/
private theorem evaluate_regular_comul :
    letI := regularPairing A φ
    let i := (regularIso A φ).inv
    (comul A ≫ (i ⊗ₘ i)) ▷ (A ⊗ A) ≫ ε_ (A ⊗ A) (D ⊗ D) =
      i ▷ (A ⊗ A) ≫ D ◁ μ[A] ≫ ε_ A D := by
  let := regularPairing A φ
  let i := (regularIso A φ).inv
  have cap : i ▷ A ≫ ε_ A D = ε_ A A := rfl
  have ev : comul A ▷ A ≫ (α_ A A A).hom ≫ A ◁ ε_ A A ≫ (ρ_ A).hom = μ[A] :=
    (tensorRightHomEquiv A A A A).symm_apply_apply μ[A]
  change (comul A ≫ (i ⊗ₘ i)) ▷ (A ⊗ A) ≫ ε_ (A ⊗ A) (D ⊗ D) = _
  rw [ExactPairing.tensor_evaluation, tensorHom_def']
  calc
    _ = (comul A ≫ A ◁ i) ▷ (A ⊗ A) ⊗≫
        (i ▷ (D ⊗ A) ≫ D ◁ ε_ A D) ▷ A ⊗≫ ε_ A D := by monoidal
    _ = (α_ A A A).inv ≫
        (comul A ▷ A ≫ (α_ A A A).hom ≫ A ◁ (i ▷ A ≫ ε_ A D) ≫ (ρ_ A).hom) ▷ A ≫
        i ▷ A ≫ ε_ A D := by rw [← whisker_exchange]; monoidal
    _ = A ◁ μ[A] ≫ ε_ A A := by
      rw [cap, ev, invariant (regularCounit A φ) (regularPairing_eval A φ), Iso.inv_hom_id_assoc]
    _ = _ := by rw [← cap, whisker_exchange_assoc]

/-- Equation (7.67) with the tensor dual made explicit. -/
theorem ofRegularIso_comul :
    letI := ofRegularIso A φ
    ComonObj.comul (X := A) = (regularIso A φ).inv ≫ dualMul A ≫
      ((regularIso A φ).hom ⊗ₘ (regularIso A φ).hom) := by
  let := regularPairing A φ
  let e := regularIso A φ
  have mate : dualMul A ▷ (A ⊗ A) ≫ ε_ (A ⊗ A) (D ⊗ D) = D ◁ μ[A] ≫ ε_ A D :=
    @rightAdjointMate_comp_evaluation C _ _ (A ⊗ A) A hasRightDualTensor _ μ[A]
  have eq : comul A ≫ (e.inv ⊗ₘ e.inv) = e.inv ≫ dualMul A := by
    let : HasRightDual (A ⊗ A) := hasRightDualTensor
    have h : (comul A ≫ (e.inv ⊗ₘ e.inv)) ▷ (A ⊗ A) ≫ ε_ (A ⊗ A) (D ⊗ D) =
        (e.inv ≫ dualMul A) ▷ (A ⊗ A) ≫ ε_ (A ⊗ A) (D ⊗ D) := by
      rw [comp_whiskerRight e.inv, Category.assoc, mate]
      exact evaluate_regular_comul A φ
    apply (cancel_mono (λ_ (D ⊗ D)).inv).mp
    have u := congrArg (tensorRightHomEquiv A (A ⊗ A) (D ⊗ D) (𝟙_ C)) h
    exact (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (A ⊗ A) A
      hasRightDualTensor _).symm.trans (u.trans
        (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ (A ⊗ A) A hasRightDualTensor _))
  change comul A = e.inv ≫ dualMul A ≫ (e.hom ⊗ₘ e.hom)
  rw [← Category.assoc, ← eq, Category.assoc, tensorHom_comp_tensorHom]
  simp

end CatLib.FrobeniusPairing
