/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:13 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram

/-! # The mixed channel of the left trivalent decomposition -/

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
theorem extra (φ : (Y ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (-M.b10*M.b21*M.c00 - M.b20*M.c01^2 - M.b20*M.c02*M.c21 + M.b20)*φ (J.single.i ≫ J.unit.i ▷ₜ (Y ⋙ Y)) +
    (-M.b22*M.c00*M.c01 + M.b22*M.c00 - M.c00*M.c01*M.c11 - M.c01*M.c02*M.c21 - M.c02*M.c11*M.c20 -
      M.c02*M.c21*M.c22)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ (A ◁ₜ J.single.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b12*M.b21*M.c00 - M.b22*M.c01^2 + M.b22*M.c01 - M.b22*M.c02*M.c21)*φ (J.single.i ≫ J.cup.i ▷ₜ (Y ⋙
      Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b22*M.c00*M.c02 + M.b22*M.c02 - M.c00*M.c01*M.c12 - M.c01*M.c02*M.c22 - M.c02*M.c12*M.c20 -
      M.c02*M.c22^2)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫
      J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (M.b10*M.b21 - M.b20*M.c00*M.e)*φ (J.unit.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (-M.b11*M.b21*M.c00 + M.b11*M.b21 - M.b21*M.c01^2 - M.b21*M.c02*M.c21)*φ (J.single.i ≫ J.single.i ▷ₜ Y ≫
      J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.b12*M.b21 - M.b22*M.c00^2 - M.c00*M.c01*M.c10 - M.c01*M.c02*M.c20 - M.c02*M.c10*M.c20 -
      M.c02*M.c20*M.c22)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.mixed.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) = 0 :=
      by
  have h₀ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ⋙ Y) ◁ₜ J.single.i)) H.triple.b2
  have h₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y)))
      H.triple.c0
  have h₂ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.unit
  have h₃ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ J.single.i ▷ₜ (Y ⋙ Y))) H.triple.b1
  have h₄ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.pass.hom ▷ₜ Y
      ≫ Y ◁ₜ f)) H.triple.c0
  have h₅ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ A ⋙ A)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y ≫ (Y ⋙
      A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.split
  have h₆ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ J.pass.hom ▷ₜ (A ⋙ Y) ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.unit
  have h₇ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫
      (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.triple.c2
  have h₈ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫
      (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.triple.c0
  have h₉ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.unit
  have h₁₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y))
      H.triple.c2
  have h₁₁ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b2
  have h₁₂ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y))
      H.triple.c1
  have h₁₃ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.b2
  have h₁₄ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y))
      H.triple.c0
  have h₁₅ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b1
  have h₁₆ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ▷ₜ Y)) H.triple.unit
  have h₁₇ := congrArg (fun (f : (Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.single.i J.single.i).symm
  have h₁₈ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.mixed.i J.single.i).symm
  have h₁₉ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (f)) (Functor.whiskerLeft_comp_whiskerRight
      J.unit.i J.single.i).symm
  have h₂₀ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ≫ (Y
      ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.single.i).symm
  have h₂₁ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ (A ◁ₜ J.fork.i) ▷ₜ
      Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.mixed.i).symm
  have h₂₂ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ J.fork.i ▷ₜ (A ⋙ Y)
      ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.mixed.i).symm
  have h₂₃ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫
      J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.mixed.i).symm
  have h₂₄ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.mixed.i).symm
  have h₂₅ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.single.i).symm
  have h₂₆ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.fork.i
      J.mixed.i).symm
  have h₂₇ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙
      Y))) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.single.i).symm
  have h₂₈ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.mixed.i).symm
  simp only [L₀,L₁,L₂,K₀,K₁,K₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,Preadditive.add_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄ h₂₅ h₂₆ h₂₇ h₂₈
  linear_combination (norm := ring1!) -h₀ + (-M.b22)*h₁ + (-M.b22*M.c02)*h₂ + (-M.b21)*h₃ + h₄ + (M.c02)*h₅
      + (-M.c02)*h₆ + (M.c02)*h₇ + (M.c01)*h₈ + (M.c01*M.c02 + M.c02*M.c22)*h₉ + (M.c01*M.c02 +
      M.c02*M.c22)*h₁₀ + (M.c01^2 + M.c02*M.c21)*h₁₁ + (M.c00*M.c01 + M.c02*M.c20)*h₁₂ + (M.c00)*h₁₃ +
      (M.b22*M.c00)*h₁₄ + (M.b21*M.c00)*h₁₅ + (M.b20*M.c00)*h₁₆ + (-M.b21)*h₁₇ + (-M.b22)*h₁₈ + (-M.b20)*h₁₉
      + (M.c01)*h₂₀ + (M.c02)*h₂₁ + (-M.c02)*h₂₂ + (M.c02)*h₂₃ + (-M.c02)*h₂₄ + (M.c01^2 + M.c02*M.c21)*h₂₅
      + (M.c01*M.c02 + M.c02*M.c22)*h₂₆ + (-M.b22*M.c01)*h₂₇ + (-M.b22*M.c02)*h₂₈


end Recouples

end Diagram

end CatLib.RankFour.AdjointE8
