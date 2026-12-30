/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:15 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram

/-! # The fourfold recoupling on the product of the generators -/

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

/-- Fourfold comparison on the AY summand. -/
theorem centre (φ : ((A ⋙ Y) ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (-M.a*M.b12*M.c01*M.c21 + M.a*M.c02*M.c12*M.c21 - M.c00*M.c01*M.c12 + M.c00*M.c12 - M.c02*M.c10*M.c11)*φ
      (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ (A ◁ₜ J.single.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b11*M.c01*M.c12 - M.c00*M.c02*M.c11 + M.c01*M.c12 - M.c02*M.c11*M.c22)*φ (A ◁ₜ J.single.i ≫ J.fork.i
      ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.a*M.b12*M.b22*M.c01 + M.a*M.b12*M.c11 - M.b12*M.c00*M.c10 - M.b22*M.c02*M.c12 + M.c02*M.c12)*φ
      (J.mixed.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.a*M.b12*M.c01*M.c22 + M.a*M.b12*M.c11 + M.a*M.c02*M.c12*M.c22 - M.a*M.c02*M.c12 - M.c00*M.c02*M.c12
      - M.c02*M.c10*M.c12)*φ (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫
      J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b10*M.c01*M.h + M.b10*M.c11)*φ ((A ◁ₜ J.unit.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b11*M.c01*M.c11 + M.b11*M.c11 - M.c00*M.c01*M.c11 - M.c02*M.c11*M.c21)*φ (A ◁ₜ J.single.i ≫ (A ◁ₜ
      J.single.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.a*M.b12*M.b21*M.c01 - M.b11*M.c00*M.c10 - M.b21*M.c02*M.c12 + M.c00*M.c10)*φ (J.mixed.i ≫ J.single.i
      ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (-M.b11*M.c01*M.c10 - M.c00^2*M.c11 + M.c01*M.c10 - M.c02*M.c11*M.c20)*φ (A ◁ₜ J.single.i ≫ J.mixed.i ▷ₜ
      Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (-M.a*M.b12*M.c01*M.c20 + M.a*M.c02*M.c12*M.c20 - M.c00^2*M.c12 - M.c02*M.c10^2 + M.c02*M.c10)*φ
      (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.mixed.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (-M.a*M.b12*M.b20*M.c01 - M.b10*M.c00*M.c10 - M.b20*M.c02*M.c12)*φ (J.mixed.i ≫ J.unit.i ▷ₜ (Y ⋙ Y)) = 0
      := by
  have h₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ⋙ Y) ◁ₜ J.single.i)) H.triple.c1
  have h₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y)))
      H.triple.c0
  have h₂ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y
      ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.stay
  have h₃ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.triple.b1
  have h₄ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y
      ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.move
  have h₅ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ J.single.i ▷ₜ (Y ⋙ Y))) H.triple.c0
  have h₆ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.single.i ≫ J.pass.hom ▷ₜ Y ≫ Y ◁ₜ f))
      H.triple.c0
  have h₇ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ A ⋙ A)) => φ (A ◁ₜ J.single.i ≫ f ▷ₜ Y ≫ (Y ⋙ A) ◁ₜ J.mixed.i
      ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.split
  have h₈ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y)
      ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.triple.c1
  have h₉ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y
      ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.stay
  have h₁₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.single.i ≫ f ▷ₜ Y)) H.triple.c2
  have h₁₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y))
      H.triple.c1
  have h₁₂ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ
      Y)) H.triple.b1
  have h₁₃ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.move
  have h₁₄ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y))
      H.triple.c2
  have h₁₅ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.mixed.i ≫ f ▷ₜ Y)) H.triple.b2
  have h₁₆ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.single.i ≫ f ▷ₜ Y)) H.triple.c1
  have h₁₇ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ▷ₜ Y)) H.triple.scalar
  have h₁₈ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.c1
  have h₁₉ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y))
      H.triple.c0
  have h₂₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.single.i ≫ f ▷ₜ Y)) H.triple.c0
  have h₂₁ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.mixed.i ≫ f ▷ₜ Y)) H.triple.b1
  have h₂₂ := congrArg (fun (f : (Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.mixed.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.single.i J.single.i).symm
  have h₂₃ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.single.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.mixed.i J.single.i).symm
  have h₂₄ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.mixed.i J.single.i).symm
  have h₂₅ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.single.i ≫ f ≫ (Y ◁ₜ J.mixed.i)
      ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.single.i).symm
  have h₂₆ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.single.i ≫ J.fork.i ▷ₜ (Y ⋙
      Y) ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.pass.hom J.mixed.i).symm
  have h₂₇ := congrArg (fun (f : (A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.fork.i J.single.i).symm
  have h₂₈ := congrArg (fun (f : (A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ
      (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.single.i).symm
  have h₂₉ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i)
      ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.fork.i
      J.mixed.i).symm
  have h₃₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ
      (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.mixed.i).symm
  have h₃₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ
      (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.single.i).symm
  have h₃₂ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.fork.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i)
      ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.mixed.i).symm
  have h₃₃ := congrArg (fun (f : (A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ
      (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.mixed.i).symm
  simp only [L₀,L₁,L₂,K₀,K₁,K₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,Preadditive.add_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄ h₂₅ h₂₆ h₂₇ h₂₈ h₂₉ h₃₀ h₃₁ h₃₂ h₃₃
  linear_combination (norm := ring1!) -h₀ + (-M.c12)*h₁ + (-M.c02*M.c12)*h₂ + (-M.c11)*h₃ +
      (-M.b12*M.c11)*h₄ + (-M.c10)*h₅ + h₆ + (M.c02)*h₇ + (M.c02)*h₈ + (M.c02*M.c12)*h₉ + (M.c02*M.c11)*h₁₀
      + (M.c02*M.c10)*h₁₁ + (M.c01)*h₁₂ + (M.b12*M.c01)*h₁₃ + (M.a*M.b12*M.c01 - M.a*M.c02*M.c12)*h₁₄ +
      (M.a*M.b12*M.c01 + M.c02*M.c12)*h₁₅ + (M.b11*M.c01)*h₁₆ + (M.b10*M.c01)*h₁₇ + (M.c00)*h₁₈ +
      (M.c00*M.c12)*h₁₉ + (M.c00*M.c11)*h₂₀ + (M.c00*M.c10)*h₂₁ + (-M.c10)*h₂₂ + (-M.c11)*h₂₃ + (-M.c12)*h₂₄
      + (M.c01)*h₂₅ + (M.c02)*h₂₆ + (-M.c02)*h₂₇ + (M.c02*M.c11)*h₂₈ + (M.a*M.b12*M.c01 -
      M.a*M.c02*M.c12)*h₂₉ + (M.a*M.b12*M.c01 + M.c02*M.c12)*h₃₀ + (-M.c01*M.c12)*h₃₁ + (-M.a*M.b12*M.c11 +
      M.a*M.c02*M.c12)*h₃₂ + (-M.a*M.b12*M.c11 - M.c02*M.c12)*h₃₃


end Recouples

end Diagram

end CatLib.RankFour.AdjointE8
