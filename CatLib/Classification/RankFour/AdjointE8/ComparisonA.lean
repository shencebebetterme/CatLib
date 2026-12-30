/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:12 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram

/-! # The fourfold recoupling on the Fibonacci letter -/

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

/-- Fourfold comparison on the A summand. -/
theorem off (φ : (A ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (M.c00*M.c10*M.h + M.c10*M.c11*M.e + M.c12*M.c20*M.h - M.e*M.h)*φ (A ◁ₜ J.unit.i ≫ J.mixed.i ▷ₜ Y ≫
      J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.c01*M.c10*M.h + M.c11^2*M.e + M.c12*M.c21*M.h)*φ (A ◁ₜ J.unit.i ≫ (A ◁ₜ J.single.i) ▷ₜ Y ≫ J.mixed.i
      ▷ₜ (Y ⋙ Y)) +
    (M.c02*M.c10*M.h + M.c11*M.c12*M.e + M.c12*M.c22*M.h)*φ (A ◁ₜ J.unit.i ≫ J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ
      J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) = 0 := by
  have h₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ J.pass.hom ▷ₜ Y ≫ Y ◁ₜ f))
      H.triple.c1
  have h₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ A ⋙ A)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫
      (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.split
  have h₂ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.fork.i ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ
      J.mixed.i) ▷ₜ Y)) H.triple.scalar
  have h₃ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y)) H.triple.c2
  have h₄ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i)
      ▷ₜ Y)) H.triple.unit
  have h₅ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y)) H.triple.c1
  have h₆ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.scalar
  have h₇ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y)) H.triple.c0
  have h₈ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.triple.unit
  have h₉ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ A)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i))
      H.trivalent
  have h₁₀ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ J.single.i ▷ₜ (Y ⋙ Y))) H.triple.scalar
  have h₁₁ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ≫ (Y ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.single.i).symm
  have h₁₂ := congrArg (fun (f : (Y ⋙ A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ J.pass.hom ▷ₜ Y ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.single.i J.mixed.i).symm
  have h₁₃ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ≫ (Y ◁ₜ J.mixed.i)
      ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.single.i).symm
  have h₁₄ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ J.fork.i ▷ₜ (Y ⋙
      Y) ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.pass.hom J.mixed.i).symm
  have h₁₅ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.fork.i J.unit.i).symm
  have h₁₆ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.unit.i).symm
  simp only [K₀,K₁,K₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
  linear_combination (norm := ring1!) -h₀ + (-M.c12)*h₁ + (-M.c12)*h₂ + (-M.c12*M.h)*h₃ + (-M.c11)*h₄ +
      (-M.c11*M.e)*h₅ + (-M.c10)*h₆ + (-M.c10*M.h)*h₇ + h₈ + (M.e)*h₉ + (M.e)*h₁₀ + h₁₁ + (M.e)*h₁₂ +
      (-M.c11)*h₁₃ + (-M.c12)*h₁₄ + (M.c12)*h₁₅ + (-M.c12*M.h)*h₁₆

/-- Fourfold comparison on the A summand. -/
theorem corner (φ : (A ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (-M.c00*M.c01*M.h - M.c01*M.c11*M.e - M.c02*M.c21*M.h + M.e*M.h)*φ (A ◁ₜ J.unit.i ≫ (A ◁ₜ J.single.i) ▷ₜ
      Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.c00^2*M.h - M.c01*M.c10*M.e - M.c02*M.c20*M.h)*φ (A ◁ₜ J.unit.i ≫ J.mixed.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y
      ⋙ Y)) +
    (-M.c00*M.c02*M.h - M.c01*M.c12*M.e - M.c02*M.c22*M.h)*φ (A ◁ₜ J.unit.i ≫ J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ
      J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) = 0 := by
  have h₀ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ⋙ Y) ◁ₜ J.single.i)) H.triple.scalar
  have h₁ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.triple.unit
  have h₂ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ J.pass.hom ▷ₜ Y ≫ Y ◁ₜ f))
      H.triple.c0
  have h₃ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ A ⋙ A)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫
      (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.split
  have h₄ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.fork.i ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ
      J.mixed.i) ▷ₜ Y)) H.triple.scalar
  have h₅ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y)) H.triple.c2
  have h₆ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i)
      ▷ₜ Y)) H.triple.unit
  have h₇ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y)) H.triple.c1
  have h₈ := congrArg (fun (f : A ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.scalar
  have h₉ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ▷ₜ Y)) H.triple.c0
  have h₁₀ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f))
      (Functor.whiskerLeft_comp_whiskerRight J.mixed.i J.single.i).symm
  have h₁₁ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ f ≫ (Y ◁ₜ J.mixed.i)
      ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.single.i).symm
  have h₁₂ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (A ◁ₜ J.unit.i ≫ J.fork.i ▷ₜ (Y ⋙
      Y) ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.pass.hom J.mixed.i).symm
  have h₁₃ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight
      J.fork.i J.unit.i).symm
  have h₁₄ := congrArg (fun (f : A ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.unit.i).symm
  simp only [K₀,K₁,K₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  linear_combination (norm := ring1!) -h₀ + (-M.h)*h₁ + h₂ + (M.c02)*h₃ + (M.c02)*h₄ + (M.c02*M.h)*h₅ +
      (M.c01)*h₆ + (M.c01*M.e)*h₇ + (M.c00)*h₈ + (M.c00*M.h)*h₉ + (-M.h)*h₁₀ + (M.c01)*h₁₁ + (M.c02)*h₁₂ +
      (-M.c02)*h₁₃ + (M.c02*M.h)*h₁₄


end Recouples

end Diagram

end CatLib.RankFour.AdjointE8
