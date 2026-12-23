/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:31:12 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SubgroupActions
public import CatLib.GroupTheory.ConjugationMultiplier
import Mathlib.Tactic.Abel

/-! # The stabilizer cocycle of a homogeneous bimodule fiber -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P Q : SubgroupDatum h}

def stabilizer (P Q : SubgroupDatum h) (g : G) :=
  P.H ⊓ Q.H.comap (rightConjugation g).toMonoidHom

variable (P Q) (g : G)
local notation "K" => stabilizer P Q g

def source : (K) →* P.H := Subgroup.inclusion inf_le_left
def target : (K) →* Q.H :=
  ((rightConjugation g).toMonoidHom.subgroupComap Q.H).comp (Subgroup.inclusion inf_le_right)

local notation "s" => source P Q g
local notation "t" => target P Q g

theorem translate (a : K) : ((s) a).val*g = g*((t) a).val := by
  change a.val*g = g*rightConjugation g a.val
  simp [← mul_assoc]

def scalar (a b : K) : kˣ :=
  P.ψ ((s) a) ((s) b) /
    (conjugationCochain ω g a b * Q.ψ ((t) a) ((t) b))

theorem scalar_cocycle (a b c : K) :
    scalar P Q g a b * scalar P Q g (a*b) c =
      scalar P Q g b c * scalar P Q g a (b*c) := by
  let j := Subgroup.inclusion (show (K) ≤ Q.H.comap (rightConjugation g).toMonoidHom
    from inf_le_right)
  have e := conjugationCochain_subgroup h g Q.H Q.ψ Q.law (j a) (j b) (j c)
  have p := P.law ((s) a) ((s) b) ((s) c)
  have d : (conjugationCochain ω g a b * Q.ψ ((t) a) ((t) b)) *
      (conjugationCochain ω g (a*b).val c * Q.ψ ((t) (a*b)) ((t) c)) =
      ω a b c * ((conjugationCochain ω g b c * Q.ψ ((t) b) ((t) c)) *
        (conjugationCochain ω g a (b*c).val * Q.ψ ((t) a) ((t) (b*c)))) := e
  simp only [scalar, div_mul_div_comm]
  rw [d, map_mul (s), map_mul (s), p]
  change (ω a b c * _) / (ω a b c * _) = _
  simp

def printedMultiplier (a b : K) : kˣ :=
  Natale.printed (fun a b c => (ω a b c)⁻¹) g a b
    (P.ψ ((s) a) ((s) b)) (Q.ψ ((t) a) ((t) b))

def gauge (a : K) : kˣ := Natale.correction (fun a b c => (ω a b c)⁻¹) g a

/-- Lemma 3.5 on the actual intersection subgroup. -/
theorem printed_comparison (n : IsNormalizedAssociator ω) (a b : K) :
    printedMultiplier P Q g a b =
      scalar P Q g a b * Natale.boundary (gauge P Q g) a b := by
  have hi : IsAssociatorCocycle (fun x y z => (ω x y z)⁻¹) := by
    intro x y z d
    simpa only [mul_inv] using congrArg Inv.inv (h x y z d)
  have ni : IsNormalizedAssociator (fun x y z => (ω x y z)⁻¹) :=
    ⟨fun x y => by simp [n.left], fun x y => by simp [n.middle], fun x y => by simp [n.right]⟩
  rw [printedMultiplier, Natale.printed_eq hi ni]
  apply congrArg (· * Natale.boundary (gauge P Q g) a b)
  apply Additive.ofMul.injective
  simp only [Natale.multiplier, scalar, conjugationCochain, ofMul_mul, ofMul_div, ofMul_inv]
  abel

end CatLib.TwistedGradedVec.SubgroupDatum
