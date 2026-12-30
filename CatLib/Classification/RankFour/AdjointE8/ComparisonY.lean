/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:12 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram

/-! # The fourfold recoupling on the trivalent letter -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

local infixr:81 " ◁ₜ " => CategoryTheory.Functor.whiskerLeft
local infixl:81 " ▷ₜ " => CategoryTheory.Functor.whiskerRight
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]

namespace Diagram
variable {A Y : C ⥤ C} {J : Diagram A Y}

namespace Recouples
variable {M : Coefficients} [Y.Additive] [Y.Linear ℂ] (H : J.Recouples M)
include H
set_option maxHeartbeats 2600000

/-- Fourfold comparison on the Y summand. -/
theorem cup (φ : (Y ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (M.b01*M.b12*M.c00 + M.b02*M.c10^2 + M.b02*M.c12*M.c20 - M.b02)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫
      J.mixed.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.b01*M.b12*M.c01 + M.b02*M.c10*M.c11 + M.b02*M.c12*M.c21)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ (A ◁ₜ
      J.single.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (M.b01*M.b12*M.c02 + M.b02*M.c10*M.c12 + M.b02*M.c12*M.c22)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.fork.i
      ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (M.b00^2 + M.b01*M.b10*M.b11 + M.b02*M.b20*M.c11)*φ (J.single.i ≫ J.unit.i ▷ₜ (Y ⋙ Y)) +
    (M.b00*M.b01 + M.b01*M.b11^2 - M.b01 + M.b02*M.b21*M.c11)*φ (J.single.i ≫ J.single.i ▷ₜ Y ≫ J.single.i
      ▷ₜ (Y ⋙ Y)) +
    (M.b00*M.b02 + M.b01*M.b11*M.b12 + M.b02*M.b22*M.c11)*φ (J.single.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ
      J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b00 + M.b01*M.b10*M.e)*φ (J.unit.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) = 0 := by
  have h₀ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ Y ◁ₜ f)) H.triple.b0
  have h₁ := congrArg (fun (f : Y ⟶ (Y ⋙ A ⋙ A)) => φ (J.single.i ≫ f ▷ₜ Y ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ
      J.mixed.i) ▷ₜ Y)) H.vacuum
  have h₂ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫
      (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.triple.c1
  have h₃ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.unit
  have h₄ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y)) H.triple.c2
  have h₅ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b2
  have h₆ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y)) H.triple.c1
  have h₇ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.b1
  have h₈ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y)) H.triple.c0
  have h₉ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b1
  have h₁₀ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ▷ₜ Y)) H.triple.unit
  have h₁₁ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b0
  have h₁₂ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ J.single.i ▷ₜ (Y ⋙ Y))) H.triple.b0
  have h₁₃ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (f)) (Functor.whiskerLeft_comp_whiskerRight
      J.single.i J.unit.i).symm
  have h₁₄ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.single.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫
      (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom
      J.mixed.i).symm
  have h₁₅ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.cup.i J.single.i).symm
  have h₁₆ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.single.i).symm
  have h₁₇ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.fork.i
      J.mixed.i).symm
  simp only [L₀,L₁,L₂,K₀,K₁,K₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,Preadditive.add_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇
  linear_combination (norm := ring1!) -h₀ + (-M.b02)*h₁ + (-M.b02)*h₂ + (-M.b02*M.c12)*h₃ +
      (-M.b02*M.c12)*h₄ + (-M.b02*M.c11)*h₅ + (-M.b02*M.c10)*h₆ + (-M.b01)*h₇ + (-M.b01*M.b12)*h₈ +
      (-M.b01*M.b11)*h₉ + (-M.b01*M.b10)*h₁₀ + (-M.b00)*h₁₁ + h₁₂ + h₁₃ + (-M.b02)*h₁₄ + (M.b02)*h₁₅ +
      (-M.b02*M.c11)*h₁₆ + (-M.b02*M.c12)*h₁₇

/-- Fourfold comparison on the Y summand. -/
theorem left (φ : (Y ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (M.b00 - M.b01*M.b10*M.e)*φ (J.single.i ≫ J.unit.i ▷ₜ (Y ⋙ Y)) +
    (M.b02*M.c00 - M.b02*M.c01*M.e)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ (A ◁ₜ J.single.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ
      (Y ⋙ Y)) +
    (-M.b01*M.b12*M.e + M.b02*M.c01)*φ (J.single.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i
      ▷ₜ (Y ⋙ Y)) +
    (-M.b02*M.c02*M.e + M.b02*M.c02)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ
      J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b00*M.e^2 + M.b01*M.b10)*φ (J.unit.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (-M.b01*M.b11*M.e + M.b01*M.b11)*φ (J.single.i ≫ J.single.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.b01*M.b12 - M.b02*M.c00*M.e)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.mixed.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙
      Y)) = 0 := by
  have h₀ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ⋙ Y) ◁ₜ J.single.i)) H.triple.b0
  have h₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y)))
      H.triple.c0
  have h₂ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.unit
  have h₃ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ J.single.i ▷ₜ (Y ⋙ Y))) H.triple.b1
  have h₄ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (Y ◁ₜ f)) H.triple.unit
  have h₅ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.b0
  have h₆ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y)) H.triple.c0
  have h₇ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b1
  have h₈ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ▷ₜ Y)) H.triple.unit
  have h₉ := congrArg (fun (f : (Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.single.i J.single.i).symm
  have h₁₀ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.mixed.i J.single.i).symm
  have h₁₁ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (f)) (Functor.whiskerLeft_comp_whiskerRight
      J.unit.i J.single.i).symm
  have h₁₂ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙
      Y))) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.single.i).symm
  have h₁₃ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.mixed.i).symm
  simp only [L₀,L₁,L₂,K₀,K₁,K₂,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,Preadditive.add_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  linear_combination (norm := ring1!) -h₀ + (-M.b02)*h₁ + (-M.b02*M.c02)*h₂ + (-M.b01)*h₃ + h₄ + (M.e)*h₅ +
      (M.b02*M.e)*h₆ + (M.b01*M.e)*h₇ + (M.b00*M.e)*h₈ + (-M.b01)*h₉ + (-M.b02)*h₁₀ + (-M.b00)*h₁₁ +
      (-M.b02*M.c01)*h₁₂ + (-M.b02*M.c02)*h₁₃


end Recouples

end Diagram

end CatLib.RankFour.AdjointE8
