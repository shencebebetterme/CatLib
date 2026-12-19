/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:14:33 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.TensorEvaluation
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Rotation of functionals on a tensor power -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.PivotalPair
open CategoryTheory MonoidalCategory Category Frobenius.PivotalTransport
open Functor.Monoidal TransportSquare
open scoped MonoidalCategory
set_option maxHeartbeats 650000
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] rightMonoidal
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
local notation "D" => doubleDual C
set_option backward.isDefEq.respectTransparency false

variable (V : PivotalPair C)

/-- The reassociation appending a final letter is pivotal. -/
def appendPair : ∀ n, word V n ⊗ V ≅ word V (n+1)
  | 0 => (λ_ V) ≪≫ (ρ_ V).symm
  | n+1 => (α_ V (word V n) V) ≪≫ whiskerLeftIso V (appendPair n)

theorem appendPair_hom (n : ℕ) : (appendPair V n).hom.1 = (append V.obj n).hom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (α_ _ _ _).hom ≫ V.obj ◁ (appendPair V n).hom.1 =
      (α_ _ _ _).hom ≫ V.obj ◁ (append V.obj n).hom
    rw [ih]
    rfl

def dualWord : ∀ n, word (dual V) n ≅ dual (word V n)
  | 0 => rightDualIso (X := 𝟙_ (PivotalPair C)) (Y₁ := 𝟙_ (PivotalPair C))
      (Y₂ := dual (𝟙_ (PivotalPair C))) exactPairingUnit (pairing _)
  | n+1 => (appendPair (dual V) n).symm ≪≫ whiskerRightIso (dualWord n) (dual V) ≪≫
      (rightDualTensorIso V (word V n)).symm

def wordCap (n : ℕ) : word (dual V) n ⊗ word V n ⟶ 𝟙_ (PivotalPair C) :=
  (dualWord V n).hom ▷ word V n ≫ ε_ (word V n) (dual (word V n))

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

def functional (n : ℕ) :
    (𝟙_ C ⟶ tensorPowerObject (dual V).obj n) ≃ₗ[k] (tensorPowerObject V.obj n ⟶ 𝟙_ C) :=
  let W := tensorPowerObject V.obj n
  (Linear.homCongr k (Iso.refl _) ((forget C).mapIso (dualWord V n) ≪≫ (λ_ (Wᘁ)).symm)).trans <|
    (tensorRightHomLinearEquiv k (𝟙_ C) W (Wᘁ) (𝟙_ C)).symm.trans <|
      Linear.homCongr k (λ_ W) (Iso.refl _)

theorem functional_apply (n : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject (dual V).obj n) :
    functional V k n f =
      (λ_ _).inv ≫ f ▷ tensorPowerObject V.obj n ≫ (wordCap V n).1 := by
  let W := tensorPowerObject V.obj n
  let g : 𝟙_ C ⟶ Wᘁ := f ≫ (dualWord V n).hom.1
  change ((λ_ W).inv ≫ (tensorRightHomEquiv _ W (Wᘁ) _).symm
    ((𝟙 _ ≫ f) ≫ (dualWord V n).hom.1 ≫ (λ_ (Wᘁ)).inv)) ≫ 𝟙 _ = _
  rw [id_comp,comp_id,← assoc f]
  erw [← tensorRightHomEquiv_whiskerRight_comp_evaluation g,Equiv.symm_apply_apply]
  unfold g
  rw [comp_whiskerRight,assoc]
  rfl

/-- The conjugate operator on functionals, obtained by rotating the dual word. -/
def barStep (m : ℕ) :
    (tensorPowerObject V.obj (m+1) ⟶ 𝟙_ C) ≃ₗ[k] (tensorPowerObject V.obj (m+1) ⟶ 𝟙_ C) :=
  (functional V k (m+1)).symm.trans ((step k (dual V) m).trans (functional V k (m+1)))

theorem barStep_pow (m r : ℕ) (f : 𝟙_ C ⟶ tensorPowerObject (dual V).obj (m+1)) :
    ((barStep V k m).toLinearMap ^ r) (functional V k (m+1) f) =
      functional V k (m+1) (((step k (dual V) m).toLinearMap ^ r) f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
    simp only [barStep,LinearEquiv.coe_coe,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem barStep_full (m : ℕ) (f : tensorPowerObject V.obj (m+1) ⟶ 𝟙_ C) :
    Commutes (wordLift V (m+1)) (εIso (D)) f (((barStep V k m).toLinearMap ^ (m+1)) f) := by
  obtain ⟨g,rfl⟩ := (functional V k (m+1)).surjective f
  have e : Commutes (εIso (D)) (wordLift (dual V) (m+1)) g
      (((step k (dual V) m).toLinearMap ^ (m+1)) g) := by
    unfold Commutes
    rw [full_turn,rightUnitIso,assoc,assoc,Iso.inv_hom_id,comp_id]
  have b : Commutes (pair (wordLift (dual V) (m+1)) (wordLift V (m+1))) (εIso (D))
      (wordCap V (m+1)).1 (wordCap V (m+1)).1 := by
    rw [rightUnitIso]
    exact (wordCap V (m+1)).2
  rw [barStep_pow,functional_apply,functional_apply]
  exact (leftUnit (wordLift V (m+1))).inverse.comp ((e.right (wordLift V (m+1))).comp b)

end CatLib.FusionCenter.PivotalPair
