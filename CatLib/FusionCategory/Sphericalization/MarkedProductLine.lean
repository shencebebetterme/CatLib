/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:10:49 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralUnit
public import CatLib.Models.GradedVec.Twist.ConjugationTensor
public import CatLib.Models.GradedVec.TwistedFusion

/-! # The central line of a central degree

In untwisted graded vector spaces, a line supported in a central degree
admits trivial conjugation transport. Its self-braiding is the identity.
When the degree squares to one, the line squares to the unit in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedCover
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false

variable (Γ : Type) [Group Γ]

theorem trivialCocycle : IsAssociatorCocycle (fun _ _ _ : Γ => (1 : ℂˣ)) := by
  simp [IsAssociatorCocycle]

/-- Complex graded spaces with the trivial associator cocycle. -/
abbrev Vec := TwistedGradedVec _ (trivialCocycle Γ)

/-- A homogeneous line regarded as an object of the untwisted model. -/
abbrev degreeLine (c : Γ) : Vec Γ := line ℂ c

variable {Γ} (c : Γ) (cent : ∀ g, Commute c g)
local notation "V" => ObjectProperty.FullSubcategory.obj (line ℂ c)

/-- Conjugation transport of the line over a central degree. -/
def transportLine {a b : Γ} (x : Γ) (p : a * x = x * b) :
    (V).obj ⟨a⟩ ≃ₗ[ℂ] (V).obj ⟨b⟩ := by
  by_cases h : a = b
  · subst b
    exact LinearEquiv.refl _ _
  · have ha : c ≠ a := by
      rintro rfl
      exact h (mul_left_cancel ((cent x).eq.symm.trans p))
    have hb : c ≠ b := by
      rintro rfl
      exact h (mul_right_cancel (p.trans (cent x).eq.symm))
    let : Subsingleton ((V).obj ⟨a⟩) := line_off ℂ ha
    let : Subsingleton ((V).obj ⟨b⟩) := line_off ℂ hb
    exact LinearEquiv.ofSubsingleton _ _

private theorem transportLine_self (x : Γ) (v : (V).obj ⟨c⟩) :
    transportLine c cent x (cent x).eq v = v := by
  simp [transportLine]

/-- The trivial action on the unique nonzero fibre. -/
def lineAction : ConjugationAction (fun _ _ _ : Γ => (1 : ℂˣ)) V where
  transport := transportLine c cent
  comp {a b d} x y p q v := by
    by_cases h : c = a
    · subst a
      have hb : c = b := mul_left_cancel ((cent x).eq.symm.trans p)
      subst b
      have hd : c = d := mul_left_cancel ((cent y).eq.symm.trans q)
      subst d
      simp [transportLine_self, doubleTheta]
    · rw [@Subsingleton.elim _ (line_off ℂ h) v 0]
      simp

/-- The canonical central lift of a line in a central degree. -/
def centralLine : Center (Vec Γ) :=
  ConjugationAction.centerObject (X := degreeLine Γ c) (trivialCocycle Γ) (lineAction c cent)

theorem centralLine_self :
    (β_ (centralLine c cent) (centralLine c cent)).hom = 𝟙 _ := by
  apply Center.ext
  apply tensorLine_hom_ext c c
  exact ((lineAction c cent).crossing_pure V (cent c).eq rfl (lineVector c) (lineVector c)).trans
    (congrArg (pureTensor V V rfl (lineVector c)) (transportLine_self c cent c (lineVector c)))

local notation "B" => centralLine c cent

private theorem centralLine_transport (x : Γ) (v : (V).obj ⟨c⟩) :
    centralTransport B x (cent x).eq v = v :=
  (centralTransport_centerObject (X := degreeLine Γ c) (lineAction c cent) x (cent x).eq v).trans
    (transportLine_self c cent x v)

theorem centralLine_tensor_fixed {a : Γ} (ha : c * c = a)
    (x : Γ) (p : a * x = x * a) (v : (V ⊗ V).obj ⟨a⟩) :
    centralTransport (B ⊗ B) x p v = v := by
  subst a
  obtain ⟨w, rfl⟩ := (lineLeftFiber V (rfl : c * c = c * c)).surjective v
  refine (centralTransport_tensor B B x (cent x).eq (cent x).eq p (lineVector c) w).trans ?_
  erw [centralLine_transport, centralLine_transport, lineLeftFiber_apply]
  simp [conjugationCochain]
  rfl

/-- A central degree of square one gives an involution in the center itself. -/
def centralLine_square (hc : c ^ 2 = 1) : B ⊗ B ≅ 𝟙_ (Center (Vec Γ)) := by
  have hcc : c * c = 1 := (sq c).symm.trans hc
  let e : (B ⊗ B).1 ≅ (𝟙_ (Center (Vec Γ))).1 :=
    GradedVec.lineTensorIso ℂ c c ≪≫ eqToIso (congrArg (line ℂ) hcc) ≪≫
      TwistedGradedVec.lineUnitIso _ (trivialCocycle Γ)
  have n : IsNormalizedAssociator (fun _ _ _ : Γ => (1 : ℂˣ)) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let f : 𝟙_ (Center (Vec Γ)) ⟶ B ⊗ B :=
    homOfInvariant n e.inv (fun x p => centralLine_tensor_fixed c cent hcc x p _)
  exact (@Center.isoMk _ _ _ _ _ f (inferInstanceAs (IsIso e.inv))).symm

end CatLib.BalancedCover
