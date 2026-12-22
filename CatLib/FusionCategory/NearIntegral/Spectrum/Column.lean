/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:39:49 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.ExceptionalPair
public import CatLib.FusionCategory.NearIntegral.Spectrum.Arithmetic
public import CatLib.Modular.GaloisPermutation

/-! # Galois row on the entire Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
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

variable (ρ p m z) in
structure Column where
  hs : p.IsSpherical
  σ : ℂ ≃ₐ[ℚ] ℂ
  ne : σ x ≠ x
  mp : 0 < m
  k : (κ : ℤ) = m*N
  swap : x + σ x = m*(N : ℂ)
  prod : x * σ x = -(N : ℂ)
  dim : D z = 1 + m*x
  quotient : D z = G / σ G
  row : ∀ i, (ribbonCenterOfSpherical ℂ p hs).sMatrix ℂ z i = D z * σ (D i)

include h in
theorem exists_column (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (km : (κ : ℤ) = m*N) : ∃ z, Nonempty (Column ρ p m z) := by
  obtain ⟨σ,ne,swap⟩ := h.swap_roots p irr
  obtain ⟨a,d,t,_⟩ := exists_galois_dualCodegree_column_dimension p hs σ.toRingEquiv
  have v : vacuum a.val ≠ 0 := by
    rw [← vacuum_induction]
    exact (mem_filter.mp a.property).2
  obtain ⟨f,nz,c⟩ := h.galois_restriction_mass p hs irr σ ne swap a.val v d
  have mc : (coeff a.val ρ : ℤ) = m := mul_left_cancel₀ h.mass_positive.ne'
    (c.trans (km.trans (mul_comm _ _)))
  have add : x + σ x = m*(N : ℂ) := by rw [add_comm,swap]; exact_mod_cast km
  refine ⟨a.val,⟨hs,σ,ne,?_,km,add,?_,?_,d,?_⟩⟩
  · rw [← mc]; positivity
  · linear_combination x * swap - h.pivotal_quadratic p
  · change pivotalDimension ℂ p a.val.rep.1 = _
    rw [← pivotalCharacter_of,f,mc,map_add,map_one,zsmul_eq_mul,map_mul,map_intCast,pivotalCharacter_of]
  · intro i
    rw [sMatrix_eq_transfer_character p _ (centerBraidingTwist_induced p) t,mul_comm]
    change _ * σ (pivotalCharacter p _) = _
    rw [pivotalCharacter_of]

namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
include W

omit [Fintype (SimpleClass (Center C))] in
theorem dim_eq (i : L) : ribbonSimpleDimension (r) i = D i := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension,centerDimension_eq_pivotalDimension p _ (centerBraidingTwist_induced p)]

omit [Fintype (SimpleClass (Center C))] in
theorem nz (i : L) : D i ≠ 0 := W.dim_eq i ▸ ribbonSimpleDimension_ne_zero (r) i

theorem square : G ^ 2 = ∑ i : L, ribbonSimpleDimension (r) i ^ 2 := by
  symm
  simpa only [ribbonTrace_id_eq_ribbonSimpleDimension] using center_ribbon_globalDimension_square p (r)
    (centerBraidingTwist_induced p)
    (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (W.hs i.rep).symm)

theorem integral (i : L) : IsIntegral ℤ (D z * W.σ (D i) / D i) := by
  have t := grothendieck_character_isIntegral (hopfLinkCharacter (r) i) (of z.rep)
  rw [hopfLinkCharacter_simple, ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq,sMatrix_swap (r) i z,W.row] at t
  exact t

omit W in
private theorem signed_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    {δ : ℂ} (e : δ^2 = ∑ i, ribbonSimpleDimension R i ^ 2) (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm (SimpleClass T), ∃ ε : SimpleClass T → ℂ,
      (∀ a, ε a = 1 ∨ ε a = -1) ∧ ∀ i,
        σ (ribbonSimpleDimension R i / δ) = ε i * (ribbonSimpleDimension R (π i) / δ) := by
  obtain ⟨π,ε,s,f⟩ := ribbon_galois_signed_permutation ℂ R hm e σ
  exact ⟨π,ε,s,fun i => by simpa only [sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension] using f i (fusionUnitClass ℂ)⟩

set_option maxHeartbeats 250000 in
theorem signed :
    ∃ π : Equiv.Perm (SimpleClass (Center C)), ∀ i,
      D z * W.σ (D i) = D (π i) ∨ D z * W.σ (D i) = -D (π i) := by
  obtain ⟨π,ε,sign,t⟩ := signed_aux (r) (centerRibbon_isModular p W.hs)
    W.square W.σ.toRingEquiv
  refine ⟨π, fun i => ?_⟩
  have e := t i
  rw [W.dim_eq, W.dim_eq] at e
  change W.σ (D i / G) = ε i * (D (π i) / G) at e
  have f : D z * W.σ (D i) = ε i * D (π i) := by
    rw [W.quotient,div_mul_eq_mul_div,mul_div_assoc,← map_div₀,e]
    have ng := sphericalGlobalDimension_ne_zero p W.hs
    field_simp
  rcases sign i with a|a <;> simp [f,a]

omit [Fintype (SimpleClass (Center C))] in
theorem inverse : W.σ (D z) = (D z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [W.dim,map_add,map_one,map_mul,map_intCast]
  linear_combination (m : ℂ)*W.swap + (m : ℂ)^2*W.prod

include h in
omit [Fintype (SimpleClass (Center C))] in
theorem twice (i : L) : W.σ (W.σ (D i)) = D i := by
  have e := congrArg W.σ W.swap
  simp only [map_add,map_mul,map_intCast] at e
  have fix : W.σ (W.σ x) = x := by linear_combination e - W.swap
  change W.σ (W.σ (pivotalDimension ℂ p i.rep.1)) = _
  dsimp only
  rw [h.dimension_mass p]
  simp only [map_add,map_mul,map_intCast,map_natCast,fix]

include h in
theorem integral_inv (i : L) : IsIntegral ℤ (D i / (D z * W.σ (D i))) := by
  have v := (W.integral i).map W.σ.toRingEquiv.toRingHom.toIntAlgHom
  change IsIntegral ℤ (W.σ _) at v
  rw [map_div₀,map_mul,W.inverse,W.twice h] at v
  convert v using 1
  ring

end Column
end Spectrum
end CatLib.IsNearIntegralAt
