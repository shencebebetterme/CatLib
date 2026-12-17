/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:00:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.IndicatorInversion
public import CatLib.FusionCategory.Center.ModularLevel

/-! # The congruence subgroup theorem for spherical Drinfeld centers

Ng–Schauenburg, Theorem 6.7. The representation with normalized Hopf
matrix and inverse ribbon twist has principal kernel at the twist level.
Translation detects the least such level.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection
open scoped MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "ρ" => centerModularRepresentation p hs r ht
local notation "lev" => ribbonTwistLevel r

/-- The principal congruence subgroup at the common twist level acts
trivially in the canonical linear modular representation of the center. -/
theorem centerCongruenceKernel : CenterCongruenceKernel p hs r ht := by
  let := fusionCategory_center ℂ (Center C)
  let : Finite (SimpleClass (Center (Center C))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Center C)))
  let P := centerPivotal p
  let hP := centerPivotal_spherical hs
  let r₂ := ribbonCenterOfSpherical ℂ P hP
  exact centerCongruenceKernel_of_primitiveInversion p hs r ht r₂ (centerBraidingTwist_induced P)
    (centerPrimitiveInversion p hs r ht) (centerPrimitiveInversion P hP r₂ (centerBraidingTwist_induced P))

/-- A principal congruence subgroup lies in the kernel exactly at multiples
of the ribbon twist level. -/
theorem center_gamma_le_ker_iff (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (ρ).ker ↔ lev ∣ m :=
  ⟨center_level_dvd_of_gamma_le_ker p hs r ht,fun h =>
    (gamma_le_of_dvd h).trans (centerCongruenceKernel p hs r ht)⟩

/-- The finite congruence action on exactly the original simple-label space. -/
def centerCongruenceMatrices : CongruenceMatrices (N := lev)
    (fun i => (twistScalar ℂ r i)⁻¹) (centerNormalizedS p r) :=
  centerCongruenceMatricesOfKernel p hs r ht (centerCongruenceKernel p hs r ht)

/-- The center modular representation has finite image of order at most
the order of the special linear group over its twist-level residue ring. -/
theorem center_modular_range_finite :
    Finite (ρ).range ∧ Nat.card (ρ).range ≤ Nat.card SL(2,ZMod lev) :=
  range_card_le_of_gamma_le_ker (ρ) (centerCongruenceKernel p hs r ht)

end CatLib.FusionCenter
