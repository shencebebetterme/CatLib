/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:48:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VacuumOrientation
public import CatLib.FusionCategory.Frobenius.TracedBraids

/-! # The directed closure problem and integrality of links -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory Contraction FusionCenter
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]


variable (r : RibbonStructure C)

/-- The algebraic braid presentation needed only for directed diagrams.
The value on empty boundaries must be obtained by partial closures,
including the allowed integral scalar factors. -/
def DirectedClosure : Prop :=
  ∀ (d : ∀ X : C, HasLeftDual X) (f : 𝟙_ C ⟶ 𝟙_ C),
    Directed r.toBraidingTwist.toPivotal (Turns r d) .one .one f () () →
    Traced r .nil .nil f

theorem Traced.unit_integral (hc : MonochromaticBraidSpectrum ℂ C)
    {f : 𝟙_ C ⟶ 𝟙_ C} (h : Traced r .nil .nil f) :
    IsIntegral ℤ ((TensorCategory.unitEndEquiv C ℂ).symm (End.of f)) := by
  let e := TensorCategory.unitEndEquiv C ℂ
  let z := e.symm (End.of f)
  have eq : z • 𝟙 (𝟙_ C) = f := congrArg End.asHom (e.apply_symm_apply (End.of f))
  have hi : IsIntegral ℤ (ribbonTrace ℂ r (𝟙_ C) f) := Traced.integral hc h
  rw [← eq,map_smul,smul_eq_mul,ribbonTrace_tensorUnit,mul_one] at hi
  exact hi

theorem integral_links {R : ExtraArrows C} (ha : DirectedClosure r)
    (hc : HighUnitBraidCharacters ℂ C) (d : ∀ X : C, HasLeftDual X)
    (hd : Admits R (Turns r d)) : IntegralLinks ℂ r.toBraidingTwist.toPivotal R :=
  fun f hf => Traced.unit_integral r ((highUnitBraidCharacters_iff ℂ).mp hc)
    (ha d f (orient_closed hd hf))


end CatLib.Frobenius.Alexander
