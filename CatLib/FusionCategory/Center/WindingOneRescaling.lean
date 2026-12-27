/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:22:33 +08:00
-/
module
public import CatLib.FusionCategory.Indicators.GeneralizedField

public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.Modular.IndicatorCongruence

/-! # Coprime winding rescaling at the twist period

All windings have traces in the twist field. A power fixing this
field leaves the trace unchanged whenever it is coprime to the degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical IntermediateField ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist) {N : ℕ} [NeZero N]
  (period : ∀ i,twistScalar ℂ r i ^ N=1)
local notation "L" => SimpleClass (Center C)

include hs period
/-- Every winding is invariant under an admissible rescaling that fixes the twist field. -/
theorem twistField_rescale (i : L) (Y : C) (m : ℕ) (l k : ℤ)
    (cop : IsCoprime ((m+1:ℕ):ℤ) k) (fixes : k ≡ 1 [ZMOD (N:ℤ)]) :
    generalizedIndicator p r ht i Y m l = generalizedIndicator p r ht i Y m (l*k) := by
  obtain ⟨t,h⟩ := fixes.dvd
  have bez : IsCoprime (N:ℤ) k := ⟨t,1,by linear_combination -h⟩
  have root := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
  apply generalizedIndicator_galois p hs r ht period i Y m l k cop bez root (1 : ℂ ≃ₐ[ℚ] ℂ)
  rw [zpow_eq_of_period (root.ne_zero (NeZero.ne N)) root.pow_eq_one fixes, zpow_one]
  rfl

/-- The coprime rescaling step of the primitive-row argument, for both
orientations of every positive degree. -/
theorem windingOne_rescale (i : L) (Y : C) (m : ℕ) (k : ℤ)
    (cop : IsCoprime ((m+1:ℕ):ℤ) k) (fixes : k≡1 [ZMOD (N:ℤ)]) :
    generalizedIndicator p r ht i Y m 1 = generalizedIndicator p r ht i Y m k ∧
    generalizedIndicator p r ht i Y m (-1) = generalizedIndicator p r ht i Y m (-k) := by
  exact ⟨by simpa only [one_mul] using twistField_rescale p hs r ht period i Y m 1 k cop fixes,
    by simpa only [neg_one_mul] using twistField_rescale p hs r ht period i Y m (-1) k cop fixes⟩

end CatLib.FusionCenter
