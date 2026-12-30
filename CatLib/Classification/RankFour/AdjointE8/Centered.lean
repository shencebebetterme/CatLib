/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:58:05 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Golden
public import CatLib.CategoryTheory.Monoidal.TensorRightCenter
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Center.Fusion

/-! # The central Fibonacci generator supplies the mixed recouplings -/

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
open Limits TensorRightComparison FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  {A : Center C} {Y : C}

namespace Splitting
variable (P : Fibonacci.Split A) (S : Y ⊗ Y ≅ ((𝟙_ C) ⊞ Y) ⊞ (A.1 ⊗ Y))

/-- The central Fibonacci splitting in the underlying category. -/
def ofCenter : Splitting A.1 Y where
  fib := {
    cup := P.cup.f, cap := P.cap.f, tr := P.tr.f, mul := P.mul.f
    cup_cap := congrArg Center.Hom.f P.cup_cap
    tr_mul := congrArg Center.Hom.f P.tr_mul
    cup_mul := congrArg Center.Hom.f P.cup_mul
    tr_cap := congrArg Center.Hom.f P.tr_cap
    total := congrArg Center.Hom.f P.total }
  pass := A.2.β Y
  square := S

local notation "U" => atom (Sigma.fst A)
local notation "V" => atom Y
local notation "UU" => prod U U
local notation "UV" => prod U V
local notation "VV" => prod V V
local notation "J" => diagram (ofCenter P S)

private theorem mixed_slide :
    tensorRight A.1 ◁ₜ (J).mixed.i ≫ (J).pass.hom ▷ₜ tensorRight Y ≫ tensorRight Y ◁ₜ (J).pass.hom =
    slide A U U ▷ₜ tensorRight Y ≫ tensorRight A.1 ◁ₜ (J).pass.hom ≫ (J).mixed.i ▷ₜ tensorRight A.1 := by
  have t := slide_naturality A U UV VV (ofCenter P S).mixed.i
  rw [slide_right,slide_right,Category.assoc] at t
  exact t

/-- The two eigenvalues of the central self-crossing determine all overlaps with A. -/
theorem central {z : ℂ}
    (f : P.tr ≫ (β_ A A).hom = z • P.tr)
    (c : P.cup ≫ (β_ A A).hom = z^2 • P.cup) : (J).Central z := by
  constructor
  · have t := slide_morphism (𝟙_ (Center C)) (unit C) V (A ⊗ A) UU P.cup
    rw [unit_slide,slide_left,Category.id_comp] at t
    exact t.symm
  · have t := slide_morphism A U V (A ⊗ A) UU P.tr
    rw [slide_left] at t
    exact t.symm
  · have t := slide_naturality A U (unit C) VV (ofCenter P S).vacuum.i
    rw [slide_right,slide_unit,Category.id_comp] at t
    exact t
  · have t := slide_naturality A U V VV (ofCenter P S).single.i
    rw [slide_right] at t
    exact t
  · have ev : (J).cup.i ≫ slide A U U = (z^2) • (J).cup.i := by
      have w : P.cup.f ≫ (A.2.β A.1).hom = z^2 • P.cup.f := congrArg Center.Hom.f c
      change transport (unit C) UU P.cup.f ≫ transport UU UU _ = _ • transport (unit C) UU P.cup.f
      rw [compose,w,smul]
    rw [mixed_slide,← Functor.whiskerRight_comp_assoc,ev,Functor.whiskerRight_smul,Linear.smul_comp]
  · have ev : (J).fork.i ≫ slide A U U = z • (J).fork.i := by
      have w : P.tr.f ≫ (A.2.β A.1).hom = z • P.tr.f := congrArg Center.Hom.f f
      change transport U UU P.tr.f ≫ transport UU UU _ = _ • transport U UU P.tr.f
      rw [compose,w,smul]
    rw [mixed_slide,← Functor.whiskerRight_comp_assoc,ev,Functor.whiskerRight_smul,Linear.smul_comp]

theorem golden_center [Simple A] (D : P.MatrixData) :
    (ofCenter D.scale S).diagram.Golden D.a := by
  apply golden
  · have e := D.scaled.unit
    change _ = (1 : ℂ) • _ at e
    rw [one_smul] at e
    have h := congrArg Center.Hom.f e
    simp only [Center.comp_f,Center.associator_inv_f] at h
    exact h
  · have h := congrArg Center.Hom.f D.scaled.move
    simp only [Fibonacci.Split.r,Fibonacci.Split.l,Fibonacci.Split.ll,Center.comp_f,
      Center.associator_inv_f,Center.add_f,Center.smul_f,Center.leftUnitor_inv_f,
      Center.rightUnitor_inv_f] at h
    exact h
  · have e := D.scaled.stay
    change _ = (1 : ℂ) • _ + _ at e
    rw [one_smul] at e
    have h := congrArg Center.Hom.f e
    simp only [Fibonacci.Split.rr,Fibonacci.Split.l,Fibonacci.Split.ll,Center.comp_f,
      Center.associator_inv_f,Center.add_f,Center.smul_f,Center.leftUnitor_inv_f] at h
    exact h

end Splitting

end CatLib.RankFour.AdjointE8
