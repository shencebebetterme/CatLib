/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:19:32 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Integration

/-! # The image of integration has trivial action -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
variable {D : C} (t : 𝟙_ C ⟶ (I.obj D).1)

private def evaluate (X : C) : (I.obj D).1 ⊗ X ⟶ X ⊗ D :=
  ((I.obj D).2.β X).hom ≫ X ◁ a.counit.app D

private theorem evaluate_left (D X : C) :
    leftAction a D ▷ X ≫ evaluate k a (D := D) X =
    (α_ A (I.obj D).1 X).hom ≫ A ◁ evaluate k a (D := D) X ≫
      (α_ A X D).inv ≫ adjointAction k a X ▷ D := by
  let Z := I.obj (𝟙_ C)
  let W := I.obj D
  let e₀ : Z.1 ⟶ 𝟙_ C := ε₀
  let e : W.1 ⟶ D := a.counit.app D
  let b := (β_ W Z).inv ≫ ((inducedModules a).obj D).a
  have h : leftAction a D ▷ X ≫ (W.2.β X).hom =
      ((Z ⊗ W).2.β X).hom ≫ X ◁ leftAction a D := b.comm X
  unfold evaluate adjointAction
  erw [← assoc, h, assoc, ← whiskerLeft_comp, left_counit]
  simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, tensorHom_def']
  calc
    _ = (α_ Z.1 W.1 X).hom ⊗≫ Z.1 ◁ (W.2.β X).hom ⊗≫
        ((Z.2.β X).hom ▷ W.1 ≫ (X ⊗ Z.1) ◁ e) ⊗≫ (X ◁ e₀) ▷ D ⊗≫ (ρ_ X).hom ▷ D := by
      dsimp only [Z,W,e,e₀]
      monoidal
    _ = _ := by rw [← whisker_exchange]; dsimp only [Z,W,e,e₀]; monoidal

variable (h : LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) t)
include h

theorem transform_action (X : C) :
    A ◁ (transform k a t).app X ≫ (α_ A X D).inv ≫ adjointAction k a X ▷ D =
      ε₀ ▷ X ≫ (λ_ X).hom ≫ (transform k a t).app X := by
  have hx : (transform k a t).app X = (λ_ X).inv ≫ t ▷ X ≫ evaluate k a (D := D) X :=
    transform_app k a t X
  rw [hx]
  calc
    _ = (ρ_ A).inv ▷ X ≫ (A ◁ t ≫ leftAction a D) ▷ X ≫ evaluate k a (D := D) X := by
      rw [comp_whiskerRight, assoc, evaluate_left]
      monoidal
    _ = _ := by unfold LeftInvariant at h; rw [h]; monoidal

theorem inclusion_action (invD : IsTensorInvertible D) (X : C) :
    A ◁ inclusion k a t X ≫ adjointAction k a X =
      ε₀ ▷ integrated k a t X ≫ (λ_ _).hom ≫ inclusion k a t X := by
  let V := integrated k a t X
  let q := projection k a t X
  let j := inclusion k a t X
  have := invD.isEquivalence_tensorRight
  have := projection_epi k a t invD X
  have : Epi (A ◁ q) := inferInstanceAs (Epi ((tensorLeft A).map q))
  apply (tensorRight D).map_injective
  apply (cancel_epi (α_ A V D).inv).mp
  apply (cancel_epi (A ◁ q)).mp
  change A ◁ q ≫ (α_ A V D).inv ≫ (A ◁ j ≫ adjointAction k a X) ▷ D =
    A ◁ q ≫ (α_ A V D).inv ≫ (ε₀ ▷ V ≫ (λ_ V).hom ≫ j) ▷ D
  calc
    _ = A ◁ (q ≫ j ▷ D) ≫ (α_ A X D).inv ≫ adjointAction k a X ▷ D := by monoidal
    _ = ε₀ ▷ X ≫ (λ_ X).hom ≫ q ≫ j ▷ D := by
      rw [show q ≫ j ▷ D = _ from projection_inclusion k a t X, transform_action k a t h]
    _ = _ := by
      erw [← leftUnitor_naturality_assoc, ← whisker_exchange_assoc ε₀ q]
      monoidal

/-- Lemma 5.2. The integration functor takes values in sums of tensor units. -/
theorem integration_trivial [IsAlgClosed k] (invD : IsTensorInvertible D) (X : C) :
    IsSumOfTensorUnits (integrated k a t X) := by
  apply trivial_of_action k a
  apply (cancel_mono (inclusion k a t X)).mp
  rw [assoc, ← inclusion_action k a t h invD]
  exact ((transferFamily (I.obj (𝟙_ C)) ε₀).naturality _).symm

end CatLib.FusionCenter.Integrals
