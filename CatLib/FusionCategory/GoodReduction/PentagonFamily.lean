/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:30:31 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonCoordinates
public import CatLib.FusionCategory.Deformation.RecouplingTangentCocycle
public import CatLib.FusionCategory.Deformation.FourthCocycle

/-! # From scalar pentagon errors to natural four-cochains -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.DavydovYetter CatLib.FusionChannels
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M}

def Supported {R : Type} [Zero R] (N : Rules I M) (P : Quad I M R) : Prop :=
  ∀ a b c d e x y s t i j r l m n, P a b c d e x y s t i j r l m n ≠ 0 →
    N.allows a b x i ∧ N.allows x c y j ∧ N.allows y d e r ∧
    N.allows c d s l ∧ N.allows b s t m ∧ N.allows a t e n

/-- The right-associated elementary tensor with three specified channels. -/
def rightFour (N : Rules I M) (W X Y Z : GradedVec k I) (a b c d e s t : I) (l m n : M) :
    Fiber W a →ₗ[k] Fiber X b →ₗ[k] Fiber Y c →ₗ[k] Fiber Z d →ₗ[k]
      Fiber (N.tensor W (N.tensor X (N.tensor Y Z))) e :=
  LinearMap.mk₂ k (fun w x =>
    (N.rightTree X Y Z b c d t (s,l,m) x).compr₂ (N.pure W _ a t e n w))
    (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp) (by intros; ext; simp)

variable (N) (P : Quad I M k)

/-- Extend the coefficient array by multilinearity. -/
def homFour (W X Y Z : GradedVec k I) :
    N.tensor (N.tensor (N.tensor W X) Y) Z ⟶ N.tensor W (N.tensor X (N.tensor Y Z)) :=
  hom fun e => N.desc _ Z e fun y d r => N.desc _ Y y fun x c j => N.desc W X x fun a b i =>
    ∑ s, ∑ l, ∑ m, ∑ t, ∑ n, P a b c d e x y s t i j r l m n • rightFour N W X Y Z a b c d e s t l m n

variable {N P}

theorem homFour_pure (h : Supported N P) (W X Y Z : GradedVec k I)
    (a b c d e x y : I) (i j r : M)
    (w : Fiber W a) (u : Fiber X b) (v : Fiber Y c) (z : Fiber Z d) :
    component (homFour N P W X Y Z) e
      (N.pure _ Z y d e r (N.pure _ Y x c y j (N.pure W X a b x i w u) v) z) =
    ∑ s, ∑ l, ∑ m, ∑ t, ∑ n, P a b c d e x y s t i j r l m n •
      N.pure W _ a t e n w (N.pure X _ b s t m u (N.pure Y Z c d s l v z)) := by
  by_cases hv : N.allows a b x i ∧ N.allows x c y j ∧ N.allows y d e r
  · simp [homFour,hv.1,hv.2.1,hv.2.2,LinearMap.sum_apply,rightFour,
      LinearMap.compr₂_apply,Rules.rightTree]
  · have zero (s t : I) (l m n : M) : P a b c d e x y s t i j r l m n = 0 := by
      by_contra hn
      obtain ⟨h₁,h₂,h₃,_⟩ := h a b c d e x y s t i j r l m n hn
      exact hv ⟨h₁,h₂,h₃⟩
    simp only [not_and_or] at hv
    rcases hv with h'|h'|h' <;> simp [Rules.pure,h',zero]

/-- The four-cochain on the special fiber. -/
def family (A : N.Recoupling k) (P : Quad I M k) : PentagonFamily A.Space := homFour N P

theorem natural (A : N.Recoupling k) (h : Supported N P) : (family A P).Natural := by
  intro W X Y Z W' X' Y' Z' w x y z
  change N.tensorHom (N.tensorHom (N.tensorHom w x) y) z ≫ homFour N P W' X' Y' Z' =
    homFour N P W X Y Z ≫ N.tensorHom w (N.tensorHom x (N.tensorHom y z))
  apply Recoupling.fourfold_ext
  intro a b c d e t u i j r v₁ v₂ v₃ v₄
  simp [homFour_pure h]

end CatLib.FusionMultiplicity.PentagonCoordinates
