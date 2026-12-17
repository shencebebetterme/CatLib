/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:36:16 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalFirstIndicator
public import CatLib.TensorCategory.Ribbon.ReversePivotal
public import CatLib.TensorCategory.Ribbon.Vafa.Balanced

/-! # Gauss sums of pivotal centers

Lin, Wang and Zheng, [*Pivotal and spherical structures on fusion categories*](https://hexagonmath.org/pdf/2612.01691v2),
Theorem 1.1. We evaluate the inverse twist sum by central induction. Complex
conjugation then interchanges the two dimensions and inverts the twist.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped ComplexConjugate
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C)

namespace FusionCenter

variable [Fintype (SimpleClass (Center C))]

/-- Theorem 1.1 of Lin, Wang and Zheng. For the balancing induced by a pivot `p`,
each of the eight Gauss sums `∑ X, dᵃ(X) * dᵇ(X) * θₓ ^ ε` of the Drinfeld center
is the global dimension of `C`. The two trace choices are independent. -/
theorem pivotal_center_gaussSum (a b : PivotalSide) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    letI := FusionCategory.center ℂ C
    ∑ X : SimpleClass (Center C),
      a.dim ℂ (centerPivotal p) X.rep * b.dim ℂ (centerPivotal p) X.rep *
        balancedTwistScalar ℂ (centerBraidingTwist p) X ^ ε =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * pivotalDimension ℂ p (i.repᘁ : C) := by
  let := FusionCategory.center ℂ C
  let t := balancedTwistScalar ℂ (centerBraidingTwist p)
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * pivotalDimension ℂ p (i.repᘁ : C)
  have dim (c : PivotalSide) (Z : Center C) :
      c.dim ℂ (centerPivotal p) Z = c.dim ℂ p Z.1 := by
    cases c
    · exact pivotalDimension_centerPivotal ℂ p Z
    · exact pivotalDimension_centerPivotal ℂ p (Zᘁ : Center C)
  have neg (x y : PivotalSide) :
      ∑ X : SimpleClass (Center C),
        x.dim ℂ (centerPivotal p) X.rep * y.dim ℂ (centerPivotal p) X.rep * (t X)⁻¹ = D := by
    simp_rw [dim]
    exact (pivotal_center_negativeGaussSum ℂ p x y).trans (categoricalDimOfIso_eq_pivotal_sum ℂ p _)
  rcases hε with rfl | rfl
  · have real : conj D = D := by
      change conj (∑ i : SimpleClass C, PivotalSide.left.dim ℂ p i.rep *
        PivotalSide.right.dim ℂ p i.rep) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, PivotalSide.conj_dim, PivotalSide.conj_dim]
      exact mul_comm _ _
    have twist (X) : conj (t X)⁻¹ = t X := by
      rw [map_inv₀, ← Complex.inv_eq_conj (Vafa.balancedTwist_norm_one (centerBraidingTwist p) X),
        inv_inv]
    have h := congrArg conj (neg a.swap b.swap)
    simp only [map_sum, map_mul, PivotalSide.conj_dim, PivotalSide.swap_swap, twist, real] at h
    simpa only [zpow_one] using h
  · simpa only [zpow_neg_one] using neg a b

/-- For half-braidings written `V ⊗ X ≅ X ⊗ V`, the crossing of `X` with `Y`
is the inverse of CatLib's crossing of `Y` with `X`. The corresponding twist
scalar is `θ(Xᘁ)⁻¹`. Reindexing by duals switches both sides and the sign. -/
theorem pivotal_center_gaussSum_reverse (a b : PivotalSide) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    letI := FusionCategory.center ℂ C
    ∑ X : SimpleClass (Center C),
      a.dim ℂ (centerPivotal p) X.rep * b.dim ℂ (centerPivotal p) X.rep *
        reversePivotalTwistScalar ℂ (centerPivotal p) X ^ ε =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * pivotalDimension ℂ p (i.repᘁ : C) := by
  let := FusionCategory.center ℂ C
  have hneg : -ε = 1 ∨ -ε = -1 := by rcases hε with rfl | rfl <;> simp
  refine Eq.trans ?_ (pivotal_center_gaussSum p a.swap b.swap (-ε) hneg)
  rw [← Equiv.sum_comp ((fusionDualClass_involutive (C := Center C) ℂ).toPerm _)]
  simp only [Function.Involutive.coe_toPerm, PivotalSide.dim_dualClass,
    reversePivotalTwistScalar_eq, fusionDualClass_involutive ℂ _, inv_zpow, zpow_neg,
    centerBraidingTwist]

end FusionCenter
end CatLib
