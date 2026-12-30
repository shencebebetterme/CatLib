/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:17:06 +08:00
-/
module

public import CatLib.GroupTheory.CategoricalGroupCohomology
public import Mathlib.Tactic.LinearCombination

/-! # Restriction and inner conjugation in degree three

The coefficient action can be nontrivial. If a conjugating element acts
trivially on coefficients, conjugate homomorphisms have identical pullbacks
to a common coefficient module. The comparison uses an explicit two-cochain.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {G H A : Type u} [Group G] [Group H] [CommGroup A]
    {ρ : H →* MulAut A} {σ : G →* MulAut A}

/-- Restriction with the target action explicitly identified. -/
def twistedPullback (f : G →* H) (h : ρ.comp f = σ) (n : ℕ) :
    groupCohomology (twistedCoefficients ρ) n →ₗ[ULift.{u} ℤ]
      groupCohomology (twistedCoefficients σ) n := by
  subst σ
  exact CoefficientTransport.pullback ρ f n

namespace IsTwistedThreeCocycle
variable {ω : H → H → H → A} (c : IsTwistedThreeCocycle ρ ω)

include c in
theorem comap_of_eq (f : G →* H) (h : ρ.comp f = σ) :
    IsTwistedThreeCocycle σ (fun i j l => ω (f i) (f j) (f l)) := by
  subst σ
  exact c.comap f

theorem pullback_class (f : G →* H) (h : ρ.comp f = σ) :
    twistedPullback f h 3 c.cohomologyClass = (c.comap_of_eq f h).cohomologyClass := by
  subst σ
  exact CoefficientTransport.pullback_three f c

/-- The prism cochain compares the restrictions along two maps intertwined
by an element in the kernel of the coefficient action. -/
theorem pullback_congr (f g : G →* H) (hf : ρ.comp f = σ) (hg : ρ.comp g = σ)
    (b : H) (hb : ρ b = 1) (q : ∀ i, g i * b = b * f i) :
    twistedPullback f hf 3 c.cohomologyClass = twistedPullback g hg 3 c.cohomologyClass := by
  rw [pullback_class,pullback_class,cohomologyClass_eq_iff]
  refine ⟨fun i j => ω b (f i) (f j) * ω (g i) (g j) b / ω (g i) b (f j),?_⟩
  intro i j l
  have h : ρ (g i) = σ i := DFunLike.congr_fun hg i
  have a := congrArg Additive.ofMul (c b (f i) (f j) (f l))
  have d := congrArg Additive.ofMul (c (g i) b (f j) (f l))
  have e := congrArg Additive.ofMul (c (g i) (g j) b (f l))
  have t := congrArg Additive.ofMul (c (g i) (g j) (g l) b)
  apply Additive.ofMul.injective
  simp only [q,hb,h,MulAut.one_apply,map_mul,map_div,ofMul_mul,ofMul_div] at a d e t ⊢
  linear_combination (norm := abel) d - a - e + t

end IsTwistedThreeCocycle

/-- Inner conjugation by a coefficient-trivial element leaves every class
in degree three unchanged under restriction. -/
theorem twistedPullback_congr (f g : G →* H) (hf : ρ.comp f = σ) (hg : ρ.comp g = σ)
    (b : H) (hb : ρ b = 1) (q : ∀ i, g i * b = b * f i) :
    twistedPullback f hf 3 = twistedPullback g hg 3 := by
  apply LinearMap.ext
  intro x
  obtain ⟨ω,c,rfl⟩ := exists_twistedThreeCocycle_of_class ρ x
  exact c.pullback_congr f g hf hg b hb q

end CatLib
