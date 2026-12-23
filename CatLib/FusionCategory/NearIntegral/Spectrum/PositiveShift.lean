/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:57:04 +08:00
-/
module

public import CatLib.Modular.PositiveFusion
public import CatLib.FusionCategory.NearIntegral.Spectrum.Cubic
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureProducts

/-! # Positivity at the Galois image of the unit -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ

namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
local notation "S" => (r).sMatrix ℂ
local notation "g" => fun j : L => (fusionMultiplicity ℂ z.rep z.rep (SimpleClass.rep j) : ℤ)
include W


local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep

open scoped ComplexOrder ComplexConjugate
local notation "M" => (Nat.castRingHom ℂ).mapMatrix (fusionMatrix ℂ z.rep) + 1
local notation "Z" => fun i j : L =>
  fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j)

omit W in
private theorem pos_aux {d e : ℂ} (nd : d ≠ 0) (ne : e ≠ 0)
    (real : conj (e/d) = e/d) {t : ℤ} (pos : 0 ≤ t)
    (eq : e/d + d/e - 2 = t) : 0 ≤ e/d + 1 := by
  have h : 0 < (t:ℂ) + 2 := add_pos_of_nonneg_of_pos (by exact_mod_cast pos) (by norm_num)
  have v := star_mul_self_nonneg (e/d)
  rw [Complex.star_def,real] at v
  have a : e/d = (e/d * (e/d) + 1) * ((t:ℂ)+2)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff h.ne',← eq]
    field_simp
    ring
  exact add_nonneg (a.symm ▸ mul_nonneg (add_nonneg v zero_le_one) (inv_nonneg.mpr h.le))
    zero_le_one

include h

theorem shifted_positive : Matrix.PosSemidef (M) := by
  apply fusion_shift_posSemidef (r) (centerRibbon_isModular p W.hs)
  intro i
  have real : conj (S z i / ribbonSimpleDimension (r) i) =
      S z i / ribbonSimpleDimension (r) i := by
    rw [map_div₀,← sMatrix_dual_left,W.self_dual,ribbonSimpleDimension_real]
  rw [W.row,W.dim_eq] at real ⊢
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · have e : E i = -D i := by
      rw [W.decomp_move h i,show D i = _ from decomp h p i,← a]
      simp
    change 0 ≤ E i / D i + 1
    rw [e,neg_div,div_self (W.nz i)]
    simp
  exact pos_aux (W.nz i) (mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr (W.nz i)))
    real (W.trace_nonneg h i) (W.trace_eq h i a).1

omit h W [Fintype (SimpleClass C)] in
theorem shifted_entry (i j : L) :
    (M) i j = (Z j i : ℂ) + if i = j then 1 else 0 := by
  rw [Matrix.add_apply,Matrix.one_apply]
  rfl

theorem square_bound (i : L) (iu : i ≠ u) (iz : i ≠ z) :
    Z z i ^ 2 ≤ F * (Z i i + 1) ∧
      (Z z i ^ 2 = F * (Z i i + 1) →
        ∀ j : L, F * (Z i j + if i = j then 1 else 0) +
          Z z i * (if u = j then 1 else 0) = Z z i * Z z j) := by
  have zu : z ≠ u := fun e => W.nontrivial (by rw [e]; exact unit (p:=p))
  have gu : Z z (u) = 1 := by
    have e : g (u) = 1 := by dsimp only; rw [fusionMultiplicity_unit,W.self_dual,ite_eq_left rfl]
    dsimp only at e ⊢
    exact_mod_cast e
  have un (j : L) : Z (u) j = if z = j then 1 else 0 :=
    (Linear.homCongr ℂ (Iso.refl j.rep) (whiskerLeftIso z.rep (fusionUnitClassRepIso ℂ) ≪≫
      ρ_ z.rep)).finrank_eq.trans (by simp [simpleClass_hom_finrank,eq_comm])
  have f : 0 < F := by exact_mod_cast W.positive h
  obtain ⟨bd,col⟩ := difference_bound (W.shifted_positive h) (u) z i F (Z z i) (Z i i+1) f
    (by simp [fusionMatrix,gu,un,zu,zu.symm]) (by simp [fusionMatrix,un,iz,iz.symm,iu])
    (by simp [fusionMatrix])
  refine ⟨bd,fun sat j => ?_⟩
  have e := col sat j
  rw [shifted_entry,shifted_entry,shifted_entry,un] at e
  dsimp only at e ⊢
  apply Nat.cast_injective (R := ℂ)
  push_cast at e ⊢
  simp only [eq_comm] at e ⊢
  linear_combination -e

end Column
end Spectrum
end CatLib.IsNearIntegralAt
