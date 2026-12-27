/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:53:31 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.TwistPowers
public import CatLib.FusionCategory.Pointed.Indicators.TensorCharacters
public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.Modular.RibbonModularRelation
public import CatLib.FusionCategory.Center.DimensionSquare

/-! # The double indicator as a sum of character pairings -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (T)
local notation "L" => SimpleClass (Z)
set_option quotPrecheck false in
local notation "d" => fun i : L => ribbonTrace ℂ (centerRibbon h) i.rep (𝟙 _)
local notation "t" => twistScalar ℂ (centerRibbon h)
local notation "θ" => doubleTheta ω

set_option maxHeartbeats 850000

variable [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]
set_option quotPrecheck false in
local notation "P" => (centerRibbon h).toBraidingTwist.toPivotal

theorem dimension :
    ∑ i : L, pivotalDimension ℂ (P) i.rep ^ 2 = (Fintype.card G : ℂ)^2 := by
  let : Finite (SimpleClass (T)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (T))
  simp_rw [← ribbonTrace_id_eq_pivotalDimension ℂ (centerRibbon h)]
  rw [center_ribbon_globalDimension_square (normalizedPivot h) (centerRibbon h)
    (centerBraidingTwist_induced _) (fun i => by
      have := simple_rightDual ℂ i.rep
      rw [normalizedPivot_simple,normalizedPivot_simple])]
  simp only [normalizedPivot_simple,one_pow,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Fintype.card_congr (degreeClasses h).symm]

omit [Fintype L] in
theorem reciprocity (a i j : L) :
    fusionMultiplicity ℂ i.rep j.rep a.rep =
      Module.finrank ℂ (j.rep ⟶ a.rep ⊗ (fusionDualClass ℂ i).rep) := by
  let e := fusionDualClassRepIso ℂ i
  rw [fusionMultiplicity,← (tensorLeftHomLinearEquiv ℂ a.rep i.rep (i.repᘁ : Z) j.rep).finrank_eq,
    ← simple_hom_finrank_swap ℂ j.rep]
  exact (Linear.homCongr ℂ (Iso.refl j.rep)
    ((β_ _ a.rep) ≪≫ (a.rep ◁ᵢ e.symm))).finrank_eq

/-- A version of the modular indicator formula with the duality moved to the
multiplicity index. It pairs j with A ⊗ i. -/
theorem modular_pairing (a : L) (l : ℕ) :
    (Fintype.card G : ℂ)^2 *
      LinearMap.trace ℂ _ (cyclicRotationLinear ℂ (P) (a.repᘁ : Z) l) =
    ∑ i : L, ∑ j : L, (Module.finrank ℂ (j.rep ⟶ a.rep ⊗ i.rep) : ℂ) *
      ((t) i ^ (l+1) / (t) j ^ (l+1)) * ((d) i * (d) j) := by
  let := FusionCategory.center ℂ (T)
  refine (congrArg (· * LinearMap.trace ℂ _ (cyclicRotationLinear ℂ (P) (a.repᘁ : Z) l))
    (dimension h).symm).trans ((modular_rotationIndicator (C := Z) (centerRibbon h)
      (centerRibbon_modular h) a l).trans ?_)
  dsimp only [ribbonIndicatorNumerator, ModularData.bantaySum]
  refine Finset.sum_equiv ((fusionDualClass_involutive («C» := Z) ℂ).toPerm _) (by simp)
    fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = (Module.finrank ℂ (j.rep ⟶ a.rep ⊗ (fusionDualClass ℂ i).rep) : ℂ) *
    ((t) (fusionDualClass ℂ i) ^ (l+1) / (t) j ^ (l+1)) *
    (ribbonTrace ℂ (centerRibbon h) (fusionDualClass ℂ i).rep (𝟙 _) *
      ribbonTrace ℂ (centerRibbon h) j.rep (𝟙 _))
  rw [reciprocity,div_pow,ribbonTwist_dual,ribbonTrace_id_eq_ribbonSimpleDimension,
    ribbonTrace_id_eq_ribbonSimpleDimension,ribbonSimpleDimension_dual]

local notation "γ" => conjugationCochain ω

omit [Fintype L] in
theorem hom_product (X Y W : Z) :
    (Module.finrank ℂ (Y ⟶ W ⊗ X) : ℂ) =
      (∑ g : G, ∑ a : G, ∑ s : G, fluxCharacter Y (g*a) s *
        ((γ s g a : ℂ)⁻¹ * (inverseFluxCharacter W g s * inverseFluxCharacter X a s))) /
        Fintype.card G := by
  rw [hom_finrank_eq_character_sum _ _ (by exact_mod_cast Fintype.card_ne_zero)]
  simp_rw [inverse_tensor,Finset.mul_sum]
  congr 1
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  simp

end CatLib.GroupIndicator
