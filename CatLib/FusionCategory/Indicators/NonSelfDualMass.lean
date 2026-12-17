/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:50:14 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SimpleInductionMeasure
public import CatLib.NumberTheory.ShortTwistPolynomials

/-! # The twist-one mass of induction from a non-self-dual simple -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib InducedUnit
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The first two indicators of a simple distinct from its dual vanish.
At a positive embedding the twist-one contribution from the unit support
in its induction is at most one third of the full induced dimension. -/
theorem nonSelfDual_inducedUnit_mass (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ} (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ))
    (pos : ∀ j, 0≤d j) (i : SimpleClass C) (unit : i≠fusionUnitClass ℂ)
    (dual : ¬Nonempty (i.rep ≅ i.repᘁ)) :
    3*(∑ b∈inducedUnitSupport (C:=C), (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b)
      ≤ d i*(∑ j,d j^2) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  let w (b : SimpleClass (Center C)) := (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  obtain ⟨nonnegative,circ,mass,one,two⟩ := inducedSimple_real_moments p hs σ val pos i unit
  change ∑ b,w b=d i*(∑ j,d j^2) at mass
  change ∑ b,w b*(z b).re=0 at one
  change ∑ b,w b*(z b^2).re=_ at two
  rw [secondIndicator_of_not_selfDual p _ dual,map_zero,Complex.zero_re,mul_zero] at two
  have upper := (short_indicator_atom_bounds w z nonnegative circ).1
  simp only [pow_one,one,two,mul_zero,add_zero,mass] at upper
  have subset (b : SimpleClass (Center C)) (hb : b∈inducedUnitSupport) : z b=1 := by
    simp [z,inducedUnitSupport_twist p r ht _ hb]
  have lower : (∑ b∈inducedUnitSupport (C:=C),w b)≤∑ b,if z b=1 then w b else 0 := by
    rw [←Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _,subset _ hb⟩)
    exact fun b _ _ => nonnegative b
  change 3*(∑ b∈inducedUnitSupport (C:=C),w b)≤_
  linarith only [lower,upper]

end CatLib.FusionCenter
