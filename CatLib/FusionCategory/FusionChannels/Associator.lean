/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels

/-! # Recoupling homogeneous triples

For fixed external labels, the associator is a change of basis from left
intermediate channels to right intermediate channels. Here the channel matrices
are orthogonal, as in the real gauges used for Ising and Fibonacci.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory
namespace CatLib.FusionChannels
variable {I k : Type z} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

/-- Recoupling coefficients in an orthogonal gauge. The two orthogonality laws
give the inverse change of basis, and the pentagon compares fourfold products. -/
structure Recoupling (k : Type z) [Field k] where
  F : I → I → I → I → I → I → k
  supported (a b c d x y : I) : F a b c d x y ≠ 0 →
    (N.allows a b x && N.allows x c d && N.allows b c y && N.allows a y d) = true
  rows (a b c d x y : I) : ∑ z, F a b c d x z * F a b c d y z =
    if x = y ∧ (N.allows a b x && N.allows x c d) then 1 else 0
  columns (a b c d x y : I) : ∑ z, F a b c d z x * F a b c d z y =
    if x = y ∧ (N.allows b c x && N.allows a x d) then 1 else 0
  triangle (a b d : I) : N.allows a b d → F a N.unit b d a b = 1
  pentagon (a b c d e x p z t : I) : ∑ y, F a b c p x y * F a y d e p t * F b c d t y z =
    F x c d e p z * F a b z e x t

variable {N}

/-- Rebracket three homogeneous vectors to the right through a fixed channel `t`. -/
def rightTree (X Y Z : GradedVec k I) (a b c d t : I) :
    Fiber X a →ₗ[k] Fiber Y b →ₗ[k] Fiber Z c →ₗ[k] Fiber (N.tensor X (N.tensor Y Z)) d :=
  LinearMap.mk₂ k (fun x y ↦ (N.pure X _ a t d x).comp (N.pure Y Z b c t y))
    (by intros; ext; simp) (by intros; ext; simp)
    (by intros; ext; simp) (by intros; ext; simp)

/-- Rebracket three homogeneous vectors to the left through a fixed channel `t`. -/
def leftTree (X Y Z : GradedVec k I) (a b c d t : I) :
    Fiber X a →ₗ[k] Fiber Y b →ₗ[k] Fiber Z c →ₗ[k] Fiber (N.tensor (N.tensor X Y) Z) d :=
  (N.pure X Y a b t).compr₂ (N.pure _ Z t c d)

variable (A : N.Recoupling k)

/-- Extend the recoupling matrix to arbitrary graded vectors by trilinearity. -/
def assocHom (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ⟶ N.tensor X (N.tensor Y Z) :=
  hom fun d ↦ N.desc _ Z d fun x c ↦ N.desc X Y x fun a b ↦
    ∑ y, A.F a b c d x y • rightTree (N := N) X Y Z a b c d y

/-- Extend the transposed recoupling matrix to obtain the inverse associator. -/
def assocInv (X Y Z : GradedVec k I) : N.tensor X (N.tensor Y Z) ⟶ N.tensor (N.tensor X Y) Z :=
  hom fun d ↦ N.desc X _ d fun a y ↦
    { toFun := fun u ↦ N.desc Y Z y fun b c ↦
        (∑ x, A.F a b c d x y • leftTree (N := N) X Y Z a b c d x) u
      map_add' := by
        intro u v
        apply N.tensor_ext
        intro b c h w z
        simp [h, Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        apply N.tensor_ext
        intro b c h w z
        simp [h] }

theorem assocHom_pure (X Y Z : GradedVec k I) (a b c d t : I)
    (u : Fiber X a) (v : Fiber Y b) (w : Fiber Z c) :
    component (assocHom A X Y Z) d (N.pure _ Z t c d (N.pure X Y a b t u v) w) =
      ∑ y, A.F a b c d t y • N.pure X _ a y d u (N.pure Y Z b c y v w) := by
  by_cases h : N.allows a b t ∧ N.allows t c d
  · simp [assocHom, h.1, h.2, LinearMap.sum_apply, rightTree]
  · have zero (y : I) : A.F a b c d t y = 0 := by
      by_contra hn
      have hs := A.supported a b c d t y hn
      simp_all
    rcases not_and_or.mp h with ha | ht <;> simp [pure, *]

theorem assocInv_pure (X Y Z : GradedVec k I) (a b c d t : I)
    (u : Fiber X a) (v : Fiber Y b) (w : Fiber Z c) :
    component (assocInv A X Y Z) d (N.pure X _ a t d u (N.pure Y Z b c t v w)) =
      ∑ x, A.F a b c d x t • N.pure _ Z x c d (N.pure X Y a b x u v) w := by
  by_cases h : N.allows b c t ∧ N.allows a t d
  · simp [assocInv, h.1, h.2, LinearMap.sum_apply, leftTree, LinearMap.compr₂_apply]
  · have zero (x : I) : A.F a b c d x t = 0 := by
      by_contra hn
      have hs := A.supported a b c d x t hn
      simp_all
    rcases not_and_or.mp h with hb | ht <;> simp [pure, *]

end CatLib.FusionChannels
