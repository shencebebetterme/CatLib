/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:47:16 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.TrivialImage

/-! # The two actions on the induction end in natural transformation coordinates -/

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
variable {D : C}


theorem evaluate_right (D X : C) :
    rightAction a D ▷ X ≫ evaluateAt k a (D := D) X =
    (α_ (I.obj D).1 A X).hom ≫ (I.obj D).1 ◁ adjointAction k a X ≫ evaluateAt k a X := by
  let Z := I.obj (𝟙_ C)
  let W := I.obj D
  let e₀ : Z.1 ⟶ 𝟙_ C := ε₀
  let e : W.1 ⟶ D := a.counit.app D
  let b := ((inducedModules a).obj D).a
  have h : rightAction a D ▷ X ≫ (W.2.β X).hom =
      ((W ⊗ Z).2.β X).hom ≫ X ◁ rightAction a D := b.comm X
  unfold evaluateAt adjointAction
  erw [← assoc, h, assoc, ← whiskerLeft_comp, right_counit]
  simp only [Center.tensor_β, Center.tensor_fst, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom, MonoidalCategory.tensorHom_def]
  calc
    _ = (α_ W.1 Z.1 X).hom ⊗≫ W.1 ◁ (Z.2.β X).hom ⊗≫
        (((W.2.β X).hom ≫ X ◁ e) ▷ Z.1 ≫ (X ⊗ D) ◁ e₀) ⊗≫ (ρ_ (X ⊗ D)).hom := by
      dsimp only [Z,W,e,e₀]
      monoidal
    _ = _ := by rw [← whisker_exchange]; dsimp only [Z,W,e,e₀]; monoidal

variable (t : 𝟙_ C ⟶ (I.obj D).1) (c : (I.obj (𝟙_ C)).1 ⟶ 𝟙_ C)

/-- Right invariance is an eigenvalue condition on the source. -/
theorem right_iff :
    RightInvariant (rightAction a D) c t ↔ ∀ X,
      adjointAction k a X ≫ (transform k a t).app X =
        c ▷ X ≫ (λ_ X).hom ≫ (transform k a t).app X := by
  have test (X : C) :
      (CentralEnd.inductionHomEquiv k a (𝟙_ C ⊗ A) D (t ▷ A ≫ rightAction a D)).app X =
        (λ_ A).hom ▷ X ≫ adjointAction k a X ≫ (transform k a t).app X := by
    rw [inductionHomEquiv_app, comp_whiskerRight, assoc, transform_app]
    change _ ≫ rightAction a D ▷ X ≫ evaluateAt k a (D := D) X = _
    rw [evaluate_right, associator_naturality_left_assoc, ← whisker_exchange_assoc]
    unfold evaluateAt
    monoidal
  have test' (X : C) :
      (CentralEnd.inductionHomEquiv k a (𝟙_ C ⊗ A) D ((𝟙_ C) ◁ c ≫ (ρ_ _).hom ≫ t)).app X =
        (λ_ A).hom ▷ X ≫ c ▷ X ≫ (λ_ X).hom ≫ (transform k a t).app X := by
    rw [inductionHomEquiv_app, transform_app]
    monoidal
  constructor
  · intro h X
    apply (cancel_epi ((λ_ A).hom ▷ X)).mp
    rw [← test, ← test', h]
  · intro h
    apply (CentralEnd.inductionHomEquiv k a (𝟙_ C ⊗ A) D).injective
    ext X
    rw [test, test', h]

/-- Left invariance is an eigenvalue condition on the target after removing D. -/
theorem left_iff :
    LeftInvariant (leftAction a D) c t ↔ ∀ X,
      A ◁ (transform k a t).app X ≫ (α_ A X D).inv ≫ adjointAction k a X ▷ D =
        c ▷ X ≫ (λ_ X).hom ≫ (transform k a t).app X := by
  have test (X : C) :
      (CentralEnd.inductionHomEquiv k a (A ⊗ 𝟙_ C) D (A ◁ t ≫ leftAction a D)).app X =
        (ρ_ A).hom ▷ X ≫ A ◁ (transform k a t).app X ≫
          (α_ A X D).inv ≫ adjointAction k a X ▷ D := by
    rw [inductionHomEquiv_app, comp_whiskerRight, assoc, transform_app]
    change _ ≫ leftAction a D ▷ X ≫ evaluateAt k a (D := D) X = _
    rw [evaluate_left]
    unfold evaluateAt
    monoidal
  have test' (X : C) :
      (CentralEnd.inductionHomEquiv k a (A ⊗ 𝟙_ C) D (c ▷ (𝟙_ C) ≫ (λ_ _).hom ≫ t)).app X =
        (ρ_ A).hom ▷ X ≫ c ▷ X ≫ (λ_ X).hom ≫ (transform k a t).app X := by
    rw [inductionHomEquiv_app, transform_app]
    monoidal
  constructor
  · intro h X
    apply (cancel_epi ((ρ_ A).hom ▷ X)).mp
    rw [← test, ← test', h]
  · intro h
    apply (CentralEnd.inductionHomEquiv k a (A ⊗ 𝟙_ C) D).injective
    ext X
    rw [test, test', h]

end CatLib.FusionCenter.Integrals
