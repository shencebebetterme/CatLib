/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:57:44 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurReflection

/-! # The regular action of the convolution algebra on the tensor square

An endomorphism acts by splitting the right leg, acting on the
middle leg, then multiplying the left two legs. This realizes
convolution by ordinary composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open UnitaryMonoidalCategory MonoidalPreadditive MonoidalLinear Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {C : Type*} [Category* C] [MonoidalCategory C]

variable [Preadditive C] [Linear ℂ C] [CStarCategory C] {A : C} [MonObj A]
local notation "d" => dagger μ[A]
local notation "m" => μ[A]

def act (x : A ⟶ A) : A ⊗ A ⟶ A ⊗ A :=
  A ◁ d ≫ A ◁ (x ▷ A) ≫ (α_ A A A).inv ≫ m ▷ A

variable [UnitaryMonoidalCategory C]

theorem act_mul (x y : A ⟶ A) :
    act x ≫ act y = act (convolution x y) := by
  let := daggerComonObj A
  have h : d ≫ A ◁ d = d ≫ (d) ▷ A ≫ (α_ A A A).hom := ComonObj.comul_assoc A
  unfold act convolution
  calc
    _ = A ◁ (d ≫ x ▷ A) ⊗≫ (m ▷ A ≫ A ◁ d) ⊗≫ A ◁ (y ▷ A) ⊗≫ m ▷ A := by monoidal
    _ = A ◁ (d ≫ x ▷ A ≫ A ◁ d) ⊗≫ (m ▷ A ≫ A ◁ y ≫ m) ▷ A := by
      rw [← whisker_exchange]
      monoidal
    _ = A ◁ (d ≫ A ◁ d ≫ x ▷ (A ⊗ A)) ⊗≫
      (((A ⊗ A) ◁ y ≫ m ▷ A ≫ m) ▷ A) := by rw [whisker_exchange,whisker_exchange_assoc]
    _ = _ := by
      rw [← assoc d,h,MonObj.mul_assoc,MonoidalCategory.tensorHom_def]
      monoidal

theorem act_unit : act (convolutionUnit A) = 𝟙 (A ⊗ A) := by
  let := daggerComonObj A
  have h : d ≫ dagger η[A] ▷ A = (λ_ A).inv := ComonObj.counit_comul A
  unfold act convolutionUnit
  calc
    _ = A ◁ (d ≫ dagger η[A] ▷ A) ⊗≫ (A ◁ η[A] ≫ m) ▷ A := by monoidal
    _ = _ := by rw [h,MonObj.mul_one]; monoidal

/-- Apply the endomorphism to the middle leg after splitting on the left. -/
def coact (x : A ⟶ A) : A ⊗ A ⟶ A ⊗ A :=
  (d) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (x ▷ A) ≫ A ◁ m

theorem dagger_act (x : A ⟶ A) : dagger (act x) = coact (dagger x) := by
  simp only [act,coact,DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
    DaggerCategory.dagger_dagger,show dagger (α_ A A A).inv = (α_ A A A).hom from
      (associator_unitary _ _ _).symm,assoc]

theorem coact_mul (x y : A ⟶ A) :
    coact (convolution x y) = coact y ≫ coact x := by
  simpa only [DaggerCategory.dagger_comp,dagger_act,DaggerCategory.dagger_dagger,
    dagger_convolution] using congrArg dagger (act_mul (dagger x) (dagger y)).symm

variable
  (frob : IsBimoduleComultiplication (dagger μ[A]))
local notation "u" => cup A

include frob in
theorem coact_slide {x y : A ⟶ A} (h : u ≫ A ◁ x = u ≫ y ▷ A) :
    coact x = act y := by
  let := daggerComonObj A
  have l : d = (ρ_ A).inv ≫ A ◁ u ≫ (α_ A A A).inv ≫ m ▷ A := split_left frob
  have r : d = (λ_ A).inv ≫ (u) ▷ A ≫ (α_ A A A).hom ≫ A ◁ m := split_right frob
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ (A ◁ u) ▷ A ⊗≫
      (m ▷ (A ⊗ A) ≫ A ◁ (x ▷ A)) ⊗≫ A ◁ m := by rw [coact,l]; monoidal
    _ = 𝟙 (A ⊗ A) ⊗≫ (A ◁ (u ≫ A ◁ x)) ▷ A ⊗≫ (m ⊗ₘ m) := by
      rw [← whisker_exchange,MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 (A ⊗ A) ⊗≫ (A ◁ u) ▷ A ⊗≫
      (A ◁ (y ▷ (A ⊗ A) ≫ A ◁ m)) ⊗≫ m ▷ A := by
      rw [h,MonoidalCategory.tensorHom_def,← whisker_exchange]
      monoidal
    _ = _ := by rw [← whisker_exchange,act,r]; monoidal

theorem coact_star (x : A ⟶ A) : coact (reflect frob x) = dagger (coact x) := by
  rw [coact_slide frob (slide frob x),← DaggerCategory.dagger_dagger (act (dagger x)),dagger_act,
    DaggerCategory.dagger_dagger]

end CatLib.QuantumSchur
