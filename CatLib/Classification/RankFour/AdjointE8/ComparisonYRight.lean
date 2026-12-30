/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:40:14 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Diagram

/-! # The mixed channel of the right trivalent decomposition -/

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
theorem side (φ : (Y ⟶ Y ⋙ Y ⋙ Y ⋙ Y) →ₗ[ℂ] ℂ) :
    (M.b22*M.c00*M.c10 - M.b22*M.c00 + M.c00*M.c10*M.c11 + M.c02*M.c11*M.c20 + M.c10*M.c12*M.c20 +
      M.c12*M.c20*M.c22)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.mixed.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.b22*M.c01*M.c10 + M.c00*M.c11^2 - M.c01*M.c10*M.z^2 + M.c02*M.c11*M.c21 - M.c02*M.c20*M.z +
      M.c11*M.c12*M.c20 + M.c12*M.c21*M.c22)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ (A ◁ₜ J.single.i) ▷ₜ Y ≫
      J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (M.b22*M.c02*M.c10 + M.c00*M.c11*M.c12 - M.c01*M.c12*M.z^2 + M.c02*M.c11*M.c22 - M.c02*M.c22*M.z +
      M.c12^2*M.c20 + M.c12*M.c22^2)*φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ
      J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (M.b10*M.b21*M.c10 + M.b20*M.c01*M.c11 + M.b20*M.c12*M.c21)*φ (J.single.i ≫ J.unit.i ▷ₜ (Y ⋙ Y)) +
    (M.b11*M.b21*M.c10 - M.b21*M.c00 + M.b21*M.c01*M.c11 + M.b21*M.c12*M.c21)*φ (J.single.i ≫ J.single.i ▷ₜ
      Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) +
    (M.b12*M.b21*M.c10 + M.b22*M.c01*M.c11 + M.b22*M.c12*M.c21 - M.c01*M.c11*M.z^2 - M.c02*M.c21*M.z)*φ
      (J.single.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y)) +
    (-M.b20*M.c00 + M.b20*M.c10*M.e)*φ (J.unit.i ▷ₜ Y ≫ J.single.i ▷ₜ (Y ⋙ Y)) = 0 := by
  have h₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ J.pass.hom ▷ₜ Y
      ≫ Y ◁ₜ f)) H.triple.c1
  have h₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ A ⋙ A)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y ≫ (Y ⋙
      A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.split
  have h₂ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ J.pass.hom ▷ₜ (A ⋙ Y) ≫ (Y ⋙ A) ◁ₜ J.mixed.i ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.unit
  have h₃ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫
      (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.triple.c2
  have h₄ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫
      (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.triple.c0
  have h₅ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) H.unit
  have h₆ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y)) H.triple.c2
  have h₇ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b2
  have h₈ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y)) H.triple.c1
  have h₉ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ (Y ◁ₜ J.single.i) ▷ₜ Y)) H.triple.b2
  have h₁₀ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y))
      H.triple.c0
  have h₁₁ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ f ▷ₜ Y)) H.triple.b1
  have h₁₂ := congrArg (fun (f : 𝟭 C ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ▷ₜ Y)) H.triple.unit
  have h₁₃ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.pass.hom ▷ₜ (Y ⋙ Y)
      ≫ (Y ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.triple.c0
  have h₁₄ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i)
      ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.unit
  have h₁₅ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ A)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y ≫ (Y ⋙
      Y) ◁ₜ J.mixed.i)) H.edge
  have h₁₆ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ J.mixed.i ▷ₜ (A ⋙ Y) ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.unit
  have h₁₇ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y)))
      H.triple.c2
  have h₁₈ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ A)) => φ (J.single.i ≫ f ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) H.scalar
  have h₁₉ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ f ≫ J.mixed.i ▷ₜ (Y ⋙ Y)))
      H.triple.c1
  have h₂₀ := congrArg (fun (f : 𝟭 C ⟶ (A ⋙ A ⋙ A)) => φ (f ▷ₜ Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.mixed.i)
      ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) H.unit
  have h₂₁ := congrArg (fun (f : (A ⋙ Y) ⟶ (Y ⋙ Y ⋙ A)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ▷ₜ Y ≫ (Y ⋙
      Y) ◁ₜ J.mixed.i)) H.trivalent
  have h₂₂ := congrArg (fun (f : Y ⟶ (Y ⋙ Y ⋙ Y)) => φ (f ≫ J.single.i ▷ₜ (Y ⋙ Y))) H.triple.b2
  have h₂₃ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ≫ (Y
      ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom
      J.single.i).symm
  have h₂₄ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i
      J.single.i).symm
  have h₂₅ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.pass.hom) ▷ₜ Y ≫ (Y ⋙ Y) ◁ₜ J.mixed.i))
      (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.mixed.i).symm
  have h₂₆ := congrArg (fun (f : (Y ⋙ A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫
      J.pass.hom ▷ₜ Y ≫ f)) (Functor.whiskerLeft_comp_whiskerRight J.single.i J.mixed.i).symm
  have h₂₇ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ (A ◁ₜ J.fork.i) ▷ₜ
      Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f)) (Functor.whiskerLeft_comp_whiskerRight
      J.mixed.i J.mixed.i).symm
  have h₂₈ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ J.fork.i ▷ₜ (A ⋙ Y)
      ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f)) (Functor.whiskerLeft_comp_whiskerRight J.mixed.i
      J.mixed.i).symm
  have h₂₉ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫
      J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f)) (Functor.whiskerLeft_comp_whiskerRight J.mixed.i
      J.mixed.i).symm
  have h₃₀ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ Y ⋙ Y ⋙ Y)) => φ (J.single.i ≫ J.cup.i ▷ₜ (Y ⋙ Y) ≫
      (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f)) (Functor.whiskerLeft_comp_whiskerRight J.mixed.i J.mixed.i).symm
  have h₃₁ := congrArg (fun (f : (A ⋙ Y ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫ f ≫ (Y
      ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.single.i).symm
  have h₃₂ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ (A ◁ₜ J.fork.i) ▷ₜ
      Y ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.mixed.i).symm
  have h₃₃ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ J.fork.i ▷ₜ (A ⋙ Y)
      ≫ (A ⋙ A) ◁ₜ J.mixed.i ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.mixed.i).symm
  have h₃₄ := congrArg (fun (f : (A ⋙ Y ⋙ A ⋙ Y) ⟶ (Y ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ A ◁ₜ J.mixed.i ≫
      J.fork.i ▷ₜ (Y ⋙ Y) ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ f ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.pass.hom J.mixed.i).symm
  have h₃₅ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ J.mixed.i ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y))
      (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.mixed.i).symm
  have h₃₆ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.pass.hom ▷ₜ (Y ⋙
      Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.single.i).symm
  have h₃₇ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.pass.hom ▷ₜ (Y ⋙ Y) ≫ (Y ◁ₜ J.mixed.i) ▷ₜ Y)) (Functor.whiskerLeft_comp_whiskerRight J.fork.i
      J.mixed.i).symm
  have h₃₈ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.pass.hom) ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ
      J.mixed.i ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.single.i).symm
  have h₃₉ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.pass.hom)
      ▷ₜ Y ≫ (A ⋙ Y) ◁ₜ J.mixed.i ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.fork.i
      J.mixed.i).symm
  have h₄₀ := congrArg (fun (f : Y ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (f ≫ (A ◁ₜ J.mixed.i) ▷ₜ Y ≫ J.mixed.i ▷ₜ (Y ⋙
      Y))) (Functor.whiskerLeft_comp_whiskerRight J.cup.i J.single.i).symm
  have h₄₁ := congrArg (fun (f : (A ⋙ A ⋙ Y) ⟶ (A ⋙ A ⋙ Y ⋙ Y)) => φ (J.cup.i ▷ₜ Y ≫ f ≫ (A ◁ₜ J.mixed.i) ▷ₜ
      Y ≫ J.mixed.i ▷ₜ (Y ⋙ Y))) (Functor.whiskerLeft_comp_whiskerRight J.fork.i J.mixed.i).symm
  simp only [L₀,L₁,L₂,K₀,K₁,K₂,cross,Functor.whiskerRight_add,Functor.whiskerLeft_add,
    Functor.whiskerRight_smul,Functor.whiskerLeft_smul,Functor.whiskerRight_comp,
    Functor.whiskerLeft_comp,Linear.comp_smul,Linear.smul_comp,Preadditive.add_comp,
    Preadditive.comp_add,Category.assoc,map_add,map_smul,smul_eq_mul] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄ h₂₅ h₂₆ h₂₇ h₂₈ h₂₉ h₃₀ h₃₁ h₃₂ h₃₃ h₃₄ h₃₅ h₃₆ h₃₇ h₃₈ h₃₉ h₄₀ h₄₁
  linear_combination (norm := ring1!) -h₀ + (-M.c12)*h₁ + (M.c12)*h₂ + (-M.c12)*h₃ + (-M.c11)*h₄ +
      (-M.c02*M.c11 - M.c12*M.c22)*h₅ + (-M.c02*M.c11 - M.c12*M.c22)*h₆ + (-M.c01*M.c11 - M.c12*M.c21)*h₇ +
      (-M.c00*M.c11 - M.c12*M.c20)*h₈ + (-M.c10)*h₉ + (-M.b22*M.c10)*h₁₀ + (-M.b21*M.c10)*h₁₁ +
      (-M.b20*M.c10)*h₁₂ + h₁₃ + (M.c02)*h₁₄ + (M.c02)*h₁₅ + (-M.c02*M.z)*h₁₆ + (M.c02*M.z)*h₁₇ +
      (M.c01)*h₁₈ + (M.c01*M.z^2)*h₁₉ + (M.c01*M.c12*M.z^2 + M.c02*M.c22*M.z)*h₂₀ + (M.c00)*h₂₁ +
      (M.c00)*h₂₂ + h₂₃ + (M.c01)*h₂₄ + (M.c02)*h₂₅ + (M.c00)*h₂₆ + (M.c02*M.z)*h₂₇ + (-M.c02*M.z)*h₂₈ +
      (M.c02*M.z)*h₂₉ + (M.c01*M.z^2)*h₃₀ + (-M.c11)*h₃₁ + (-M.c12)*h₃₂ + (M.c12)*h₃₃ + (-M.c12)*h₃₄ +
      (M.c12)*h₃₅ + (-M.c01*M.c11 - M.c12*M.c21)*h₃₆ + (-M.c02*M.c11 - M.c12*M.c22)*h₃₇ + (-M.c01*M.z^2)*h₃₈
      + (-M.c02*M.z)*h₃₉ + (M.c01*M.c11*M.z^2 + M.c02*M.c21*M.z)*h₄₀ + (M.c01*M.c12*M.z^2 +
      M.c02*M.c22*M.z)*h₄₁


end Recouples

end Diagram

end CatLib.RankFour.AdjointE8
