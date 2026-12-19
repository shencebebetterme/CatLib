/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:19:26 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.Recognition
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import CatLib.GroupTheory.AssociatorTransgression
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Recovering the conjugation obstruction from the coset equations -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

/-- A group-only test. In particular the second group need not be
presented in advance as an extension. -/
def Criterion (ω : G → G → G → A) (θ : B → B → B → A) : Prop :=
  ∃ (H : Subgroup G) (_ : IsMulCommutative H) (_n : H.Normal),
    ∃ (u : Section (QuotientGroup.mk' H)) (m : Input u ω), m.Presents θ

namespace Input
variable {u : Section π} (m : Input u ω)

theorem restriction {H : Subgroup G} (sub : ∀ a : H, π a.val = 1) :
    IsSubgroupAlgebraCochain ω H (fun a b => (m.μ 1 a.val b.val)⁻¹) := by
  intro a b c
  have e := m.moduleLaw 1 a.val b.val c.val
  rw [sub,mul_one] at e
  apply Additive.ofMul.injective
  replace e := congrArg Additive.ofMul e
  simp only [Subgroup.coe_mul,ofMul_mul,ofMul_inv] at e ⊢
  linear_combination (norm := abel) e

def correction (x a : G) : A :=
  m.μ 1 x (rightConjugation x a) / (m.μ 1 a x * m.η (π x) 1 (rightConjugation x a))

theorem conjugation (x a b : G) (ha : π a = 1) :
    (m.μ 1 a b)⁻¹ * m.correction x (a*b) =
      m.correction x a * m.correction x b *
        (conjugationCochain ω x a b * (m.μ 1 (rightConjugation x a) (rightConjugation x b))⁻¹) := by
  have slide (g : G) : x * rightConjugation x g = g*x := by simp [rightConjugation,← mul_assoc]
  have p := m.moduleLaw 1 a b x
  have r := m.moduleLaw 1 a x (rightConjugation x b)
  have t := m.moduleLaw 1 x (rightConjugation x a) (rightConjugation x b)
  have v := m.relation (π x) 1 (rightConjugation x a) (rightConjugation x b)
  have h : π (rightConjugation x a) = 1 := by simp [rightConjugation,ha]
  rw [ha,one_mul] at p
  rw [ha,one_mul,slide] at r
  rw [one_mul,slide] at t
  rw [h,one_mul,mul_one] at v
  apply Additive.ofMul.injective
  replace p := congrArg Additive.ofMul p
  replace r := congrArg Additive.ofMul r
  replace t := congrArg Additive.ofMul t
  replace v := congrArg Additive.ofMul v
  simp only [correction,conjugationCochain,map_mul,ofMul_mul,ofMul_div,ofMul_inv] at p r t v ⊢
  linear_combination (norm := abel) p - r + t + v

end Input

end CatLib.Naidu
