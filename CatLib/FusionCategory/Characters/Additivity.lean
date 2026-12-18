/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:45:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.FormalCodegreeFusion
public import CatLib.TensorCategory.Pivotal.Character

/-! # Additivity of internal characters -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

section
attribute [local instance 2000] RightRigidCategory.rightDual
variable [RightRigidCategory C] (p : PivotalStructure C) {T : C} (g : tensorLeft T ⟶ 𝟭 C)

private def traceCap (X : C) : T ⊗ X ⊗ (Xᘁ : C) ⟶ 𝟙_ C :=
  (α_ T X (Xᘁ : C)).inv ≫ (g.app X) ▷ (Xᘁ : C) ≫ pivotalCap p X

private theorem traceCap_slide {X Y : C} (f : X ⟶ Y) :
    T ◁ (f ▷ (Yᘁ : C)) ≫ traceCap p g Y =
      T ◁ (X ◁ fᘁ) ≫ traceCap p g X := by
  have hn : T ◁ f ≫ g.app Y = g.app X ≫ f := g.naturality f
  unfold traceCap
  rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
    ← assoc ((T ◁ f) ▷ _), ← comp_whiskerRight, hn, comp_whiskerRight,
    assoc, pivotalCap_slide p f]
  exact congrArg ((α_ T X (Yᘁ : C)).inv ≫ ·)
    (whisker_exchange_assoc (g.app X) (rightAdjointMate f) (pivotalCap p X)).symm

private theorem close_eq (X : C) :
    closeStrand (η_ X (Xᘁ)) (pivotalCap p X) (g.app X) =
    (ρ_ T).inv ≫ T ◁ η_ X (Xᘁ) ≫ traceCap p g X := by
  unfold closeStrand traceCap
  monoidal

end

variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] (p : PivotalStructure C)

/-- A natural action of an arbitrary parameter has additive pivotal partial trace. -/
theorem closeStrand_shortExact {T : C} (g : tensorLeft T ⟶ 𝟭 C)
    (S : ShortComplex C) (h : S.ShortExact) :
    closeStrand (η_ S.X₂ (S.X₂ᘁ)) (pivotalCap p S.X₂) (g.app S.X₂) =
    closeStrand (η_ S.X₁ (S.X₁ᘁ)) (pivotalCap p S.X₁) (g.app S.X₁) +
    closeStrand (η_ S.X₃ (S.X₃ᘁ)) (pivotalCap p S.X₃) (g.app S.X₃) := by
  let := (tensorLeftAdjunction (ᘁT) T).isLeftAdjoint
  let e := tensorRight_shortExact (S.X₂ᘁ) h
  have := e.mono_f
  have : Mono (S.f ▷ (S.X₁ᘁ : C)) := (tensorRight_shortExact (S.X₁ᘁ) h).mono_f
  have : Epi (S.g ▷ (S.X₃ᘁ : C)) := (tensorRight_shortExact (S.X₃ᘁ) h).epi_g
  rw [close_eq, close_eq, close_eq, ← Preadditive.comp_add]
  apply congrArg ((ρ_ T).inv ≫ ·)
  refine add_closures (tensorLeft T) (η_ S.X₁ (S.X₁ᘁ)) (η_ S.X₂ (S.X₂ᘁ)) (η_ S.X₃ (S.X₃ᘁ))
    (traceCap p g S.X₁) (traceCap p g S.X₂) (traceCap p g S.X₃)
    (S.f ▷ (S.X₂ᘁ : C)) (S.g ▷ (S.X₂ᘁ : C)) (S.X₂ ◁ S.gᘁ)
    (S.g ▷ (S.X₃ᘁ : C)) (S.X₃ ◁ S.gᘁ)
    (S.X₁ ◁ S.fᘁ) (S.f ▷ (S.X₁ᘁ : C)) (S.X₂ ◁ S.fᘁ)
    (fun {_} f z => e.exact.lift' f z)
    (coevaluation_comp_rightAdjointMate S.g).symm (whisker_exchange _ _)
    (coevaluation_comp_rightAdjointMate S.f) (whisker_exchange _ _).symm ?_
    (traceCap_slide p g S.f) (traceCap_slide p g S.g).symm
  rw [← whiskerLeft_comp, ← comp_rightAdjointMate, S.zero]
  simp [rightAdjointMate]


/-- Additivity for Shimizu’s Corollary 4.2, with arbitrary central coefficients. -/
theorem transfer_shortExact (Z : Center C) (f : Z.1 ⟶ 𝟙_ C)
    (S : ShortComplex C) (h : S.ShortExact) :
    transfer p S.X₂ Z f = transfer p S.X₁ Z f + transfer p S.X₃ Z f :=
  closeStrand_shortExact p (transferFamily Z f) S h

end CatLib.FusionCenter
