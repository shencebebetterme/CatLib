/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:21:29 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.FusionCategory.Center.RibbonCenter
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # The squared-twist measure on a spherical center

The squared central dimensions give weights of total mass one. Every
Galois conjugate of a weight stays nonnegative, and every squared twist
is a root of unity.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib
open scoped ComplexConjugate Matrix
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

section Spherical
variable {E : Type*} [Category* E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [RigidCategory E] [MonoidalPreadditive E] [IsFusionCategory ℂ E] [Fintype (SimpleClass E)]
  [IsFusionCategory ℂ (Center E)] [Fintype (SimpleClass (Center E))]
  (p : PivotalStructure E) (h : p.IsSpherical)

/-- Normalized square of the spherical dimension of a central simple. -/
def centerWeight (b : SimpleClass (Center E)) : ℂ :=
  (pivotalDimension ℂ p b.rep.1 / ∑ i : SimpleClass E, pivotalDimension ℂ p i.rep ^ 2)^2

/-- Squared twist of a central simple for the ribbon structure induced by the pivot. -/
def centerTwistSquare (b : SimpleClass (Center E)) : ℂ :=
  twistScalar ℂ (FusionCenter.ribbonCenterOfSpherical ℂ p h) b ^ 2

/-- The spherical global dimension formula, Vafa's theorem, and total reality
give the three measure axioms at the actual center. -/
theorem centerMeasure_properties :
    (∑ b, centerWeight p b = 1) ∧
    (∀ (σ : ℂ ≃ₐ[ℚ] ℂ) b, 0 ≤ (σ (centerWeight p b)).re ∧ (σ (centerWeight p b)).im = 0) ∧
    (∀ b, ∃ n : ℕ, 0 < n ∧ centerTwistSquare p h b ^ n = 1) := by
  let r := FusionCenter.ribbonCenterOfSpherical ℂ p h
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  let D := ∑ i : SimpleClass E, pivotalDimension ℂ p i.rep ^ 2
  have hn : D ≠ 0 := sphericalGlobalDimension_ne_zero p h
  refine ⟨?_, fun σ b => sphericalWeight_galois_nonnegative p h σ b.rep.1, ?_⟩
  · have sum := center_ribbon_globalDimension_square p r ht
      (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := E)).symm (h i.rep).symm)
    simp_rw [centerDimension_eq_pivotalDimension p r ht] at sum
    simp only [centerWeight, div_pow, ← Finset.sum_div, sum]
    exact div_self (pow_ne_zero _ hn)
  · intro b
    obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    exact ⟨m, hm, by change (twistScalar ℂ r b ^ 2)^m = 1; rw [pow_right_comm, he, one_pow]⟩

end Spherical

end CatLib.FusionCenter
