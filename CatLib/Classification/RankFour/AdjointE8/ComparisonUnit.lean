/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:11 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram

/-! # The fourfold recoupling on the tensor unit -/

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

/-- Fourfold comparison on the unit summand. -/
theorem top (φ : (𝟭 C ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (M.b00^2 + M.b01*M.b10*M.e + M.b02*M.b20*M.h - 1)*φ (J.unit.i ≫ J.unit.i ▷ₜ (Y ⋙ Y)) +
    (M.b00*M.b01 + M.b01*M.b11*M.e + M.b02*M.b21*M.h)*φ (J.unit.i ≫ J.single.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.b00*M.b02 + M.b01*M.b12*M.e + M.b02*M.b22*M.h)*φ (J.unit.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) = 0 := by
  have h₀ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ Y ◁ₜ f)) H.triple.b0
  have h₁ := congrArg (fun (f : Y ⟶ (Y ⋙ A ⋙ A)) => φ (J.unit.i ≫ f ▷ₜ Y ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ
      J.mixed.i) ▷ₜ Y)) H.vacuum
  have h₂ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ
      J.mixed.i) ▷ₜ Y)) H.triple.scalar
  have h₃ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ f ▷ₜ Y)) H.triple.b2
  have h₄ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.unit
  have h₅ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ f ▷ₜ Y)) H.triple.b1
  have h₆ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ f ▷ₜ Y)) H.triple.b0
  have h₇ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (f)) (Functor.whiskerLeft_comp_whiskerRight
      J.unit.i J.unit.i).symm
  have h₈ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A
      ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom
      J.mixed.i).symm
  have h₉ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.cup.i J.unit.i).symm
  have h₁₀ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.unit.i).symm
  simp only [L₀,L₁,L₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  linear_combination (norm := ring1!) -h₀ + (-M.b02)*h₁ + (-M.b02)*h₂ + (-M.b02*M.h)*h₃ + (-M.b01)*h₄ +
      (-M.b01*M.e)*h₅ + (-M.b00)*h₆ + h₇ + (-M.b02)*h₈ + (M.b02)*h₉ + (-M.b02*M.h)*h₁₀

/-- Fourfold comparison on the unit summand. -/
theorem bottom (φ : (𝟭 C ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (M.b00*M.b20 + M.b10*M.b21*M.e + M.b20*M.b22*M.h)*φ (J.unit.i ≫ J.unit.i ▷ₜ (Y ⋙ Y)) +
    (M.b01*M.b20 + M.b11*M.b21*M.e + M.b21*M.b22*M.h)*φ (J.unit.i ≫ J.single.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.b02*M.b20 + M.b12*M.b21*M.e + M.b22^2*M.h - M.h^2*M.z^2)*φ (J.unit.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ
      J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) = 0 := by
  have h₀ := congrArg (fun (f : Y ⟶ (Y ⋙ A ⋙ A)) => φ (J.unit.i ≫ f ▷ₜ Y ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ
      J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.vacuum
  have h₁ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ Y ◁ₜ f)) H.triple.b2
  have h₂ := congrArg (fun (f : Y ⟶ (Y ⋙ A ⋙ A)) => φ (J.unit.i ≫ f ▷ₜ Y ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ
      J.mixed.i) ▷ₜ Y)) H.vacuum
  have h₃ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ
      J.mixed.i) ▷ₜ Y)) H.triple.scalar
  have h₄ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ f ▷ₜ Y)) H.triple.b2
  have h₅ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.unit
  have h₆ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ f ▷ₜ Y)) H.triple.b1
  have h₇ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ f ▷ₜ Y)) H.triple.b0
  have h₈ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ
      J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.triple.scalar
  have h₉ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ A)) => φ (J.unit.i ≫ f ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.scalar
  have h₁₀ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ≫ A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.triple.scalar
  have h₁₁ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A
      ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i))
      (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.mixed.i).symm
  have h₁₂ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i))
      (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.unit.i).symm
  have h₁₃ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i
      J.unit.i).symm
  have h₁₄ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A
      ◁ₜ J.pass.hom) ▷ₜ Y ≫ f)) (Functor.whiskerLeft_comp_whiskerRight J.mixed.i J.mixed.i).symm
  have h₁₅ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.unit.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A
      ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom
      J.mixed.i).symm
  have h₁₆ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.cup.i J.unit.i).symm
  have h₁₇ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.unit.i).symm
  have h₁₈ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.unit.i).symm
  have h₁₉ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙
      Y))) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.unit.i).symm
  simp only [L₀,L₁,L₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉
  linear_combination (norm := ring1!) h₀ - h₁ + (-M.b22)*h₂ + (-M.b22)*h₃ + (-M.b22*M.h)*h₄ + (-M.b21)*h₅ +
      (-M.b21*M.e)*h₆ + (-M.b20)*h₇ + h₈ + (M.h)*h₉ + (M.h*M.z^2)*h₁₀ + h₁₁ - h₁₂ + (M.h)*h₁₃ +
      (M.h*M.z^2)*h₁₄ + (-M.b22)*h₁₅ + (M.b22)*h₁₆ + (-M.b22*M.h)*h₁₇ + (-M.h*M.z^2)*h₁₈ + (M.h^2*M.z^2)*h₁₉


end Recouples

end Diagram

end CatLib.RankFour.AdjointE8
