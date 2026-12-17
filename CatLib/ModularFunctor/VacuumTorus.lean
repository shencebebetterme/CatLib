/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:40:13 +08:00
-/
module

public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.Modular.OrientedHopfLink
public import CatLib.ModularFunctor.TorusSurgery

/-! # Simple-label coordinates on the vacuum torus and Kirby projection -/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory Limits FusionCenter Matrix
open scoped Classical MatrixGroups
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "V" => 𝟙_ C ⟶ handleObject (C := C) k

/-- A simple handle channel is the scalar line. Under the tensor adjunction
and the chosen dual representative its generator is the coevaluation. -/
def handleChannelLine (j : Fin (Fintype.card L)) : k ≃ₗ[k] (𝟙_ C ⟶ handleSummand k j) := by
  let i := (Fintype.equivFin L).symm j
  let Z := (i.repᘁ : C)
  letI : Simple Z := simple_rightDual k i.rep
  let e : (fusionDualClass k i).rep ≅ Z := SimpleClass.repOfIso _
  let scalars : k ≃ₗ[k] (Z ⟶ Z) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 Z))
    ⟨smul_left_injective k (id_nonzero Z), endomorphism_simple_eq_smul_id k⟩
  exact scalars ≪≫ₗ Linear.homCongr k (ρ_ Z).symm (Iso.refl Z) ≪≫ₗ
    tensorLeftHomLinearEquiv k (𝟙_ C) i.rep Z Z ≪≫ₗ
    Linear.homCongr k (Iso.refl _) (whiskerLeftIso i.rep e.symm)

/-- Projection onto the simple channels followed by Schur's lemma gives
canonical coordinates for `Hom(𝟙,H)` indexed by the simple labels. -/
def vacuumTorusCoordinates : V ≃ₗ[k] (L → k) :=
  homBiproductLinearEquiv k (𝟙_ C) (handleSummand k) ≪≫ₗ
    LinearEquiv.piCongrRight (fun j => (handleChannelLine k j).symm) ≪≫ₗ
    LinearEquiv.funCongrLeft k k (Fintype.equivFin L)

/-- Transfer invertible simple-label matrices to automorphisms of the actual
one-handle block by its categorical simple-channel coordinates. -/
def vacuumTorusOperators : GL L k ≃* LinearMap.GeneralLinearGroup k (V) :=
  Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.congrLinearEquiv (vacuumTorusCoordinates k).symm)

variable [BraidedCategory C] (r : RibbonStructure C) (hm : r.IsModular k)
local notation "d" => ribbonSimpleDimensionOver k r
local notation "D" => ∑ i : L, d i ^ 2
local notation "g" => positiveGaussSum k r
local notation "gm" => negativeGaussSum k r
include hm

/-- In charge one choose the rank equal to the positive Gauss sum. The vacuum
torus then has an ordinary linear modular action with the unmodified twist.
The displayed matrices are expressed in the simple-channel coordinates. -/
theorem vacuumTorus_zeroCharge (charge : g = gm) :
    ∃ ρ : SL(2, ℤ) →* LinearMap.GeneralLinearGroup k (V),
      ((vacuumTorusOperators k).symm (ρ ModularGroup.S)).val = g⁻¹ • hopfLinkMatrix k r ∧
      ((vacuumTorusOperators k).symm (ρ ModularGroup.T)).val = diagonal (twistScalar k r) := by
  have hg : g ^ 2 = D := by rw [sq, ← positive_mul_negativeGaussSum k r hm, ← charge]
  have hn : g ≠ 0 := fun h => ribbonGlobalDimension_ne_zero_over k r hm (by simpa [h] using hg.symm)
  obtain ⟨ρ, hs, ht⟩ := exists_oriented_modular_representation k r hm hg
    (ζ := (1 : k)) (by simp [hn])
  exact ⟨(vacuumTorusOperators k).toMonoidHom.comp ρ, by simpa using hs, by simpa using ht⟩

/-- The square of the normalized positive Gauss sum is the BK central charge
`p⁺/p⁻` for either chosen square root of the global dimension. -/
theorem surgeryAnomaly_square (δ : kˣ) (hδ : (δ : k)^2 = D) :
    ((surgeryAnomaly k r hm δ : kˣ) : k)^2 = g / gm := by
  change (g / (δ : k)) ^ 2 = g / gm
  have hg := positive_mul_negativeGaussSum k r hm
  have hn : gm ≠ 0 := right_ne_zero_of_mul (hg.trans_ne (ribbonGlobalDimension_ne_zero_over k r hm))
  rw [div_pow, hδ, ← hg]
  field_simp

/-- The untwisted dimension-weighted loop divided by global dimension
projects onto the vacuum isotypic summand of an arbitrary color. -/
def kirbyVacuumProjector (X : C) : X ⟶ X := D⁻¹ • weightedEncircling k r d X

/-- Precomposing the Kirby projector with a map from a simple color either
preserves the map from the vacuum or kills it. -/
theorem kirbyVacuumProjector_on_simple {X : C} (i : L) (a : i.rep ⟶ X) :
    a ≫ kirbyVacuumProjector k r X = if i = fusionUnitClass k then a else 0 := by
  rw [kirbyVacuumProjector, Linear.comp_smul, weightedEncircling_naturality,
    dimension_encircling k r hm]
  split_ifs <;> simp [Linear.smul_comp, smul_smul, ribbonGlobalDimension_ne_zero_over k r hm]

/-- Two successive normalized Kirby loops around an open color equal one. -/
theorem kirbyVacuumProjector_idempotent (X : C) :
    kirbyVacuumProjector k r X ≫ kirbyVacuumProjector k r X = kirbyVacuumProjector k r X := by
  apply hom_ext_from_simple k
  intro i a
  by_cases hi : i = fusionUnitClass k <;>
    simp [← Category.assoc, kirbyVacuumProjector_on_simple k r hm, hi]

omit hm in
/-- The algebraic meridian twist acts on each cut-label summand by its
twist scalar. Since the vacuum label has twist one, it fixes the handle cup. -/
theorem handleVacuum_meridian :
    handleVacuum (C := C) k ≫ biproduct.map (fun j : Fin (Fintype.card L) =>
        twistScalar k r ((Fintype.equivFin L).symm j) • 𝟙 (handleSummand k j)) =
      handleVacuum k := by
  simp [handleVacuum, Category.assoc, biproduct.ι_map, twistScalar_vacuum_over]

/-- Independent operations on all `n` handles, in the order used in
`surfaceObject`. -/
def handlewiseMap : (n : ℕ) → (Fin n → (handleObject (C := C) k ⟶ handleObject k)) →
      (surfaceObject (C := C) k n [] ⟶ surfaceObject k n [])
  | 0, _ => 𝟙 _
  | n+1, f => f 0 ⊗ₘ handlewiseMap n (fun j => f j.succ)

omit hm [BraidedCategory C] in
/-- Independent handle operations fixing the single vacuum preserve the
genus-`n` state. This includes a meridian twist on any subset of the handles. -/
theorem handlebodyState_handlewise (n : ℕ)
    (f : Fin n → (handleObject (C := C) k ⟶ handleObject k))
    (fixes : ∀ j, handleVacuum k ≫ f j = handleVacuum k) :
    handlebodyState (C := C) k n ≫ handlewiseMap k n f = handlebodyState k n := by
  induction n with
  | zero => simp [handlewiseMap]
  | succ n ih =>
    simp only [handlewiseMap, handlebodyState, Category.assoc, tensorHom_comp_tensorHom]
    rw [fixes, ih _ (fun j => fixes j.succ)]

end CatLib.ModularFunctor
