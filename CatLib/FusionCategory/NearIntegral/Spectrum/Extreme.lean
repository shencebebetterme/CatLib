/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:42:05 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Column

/-! # Four possible eigenvalues on the Galois row -/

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

namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
include W


omit W [Fintype (SimpleClass (Center C))] in
theorem ordinary_nonneg (i : L) : 0 ≤ A i :=
  sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

omit [Fintype (SimpleClass (Center C))] in
theorem independent {a b c d : ℤ}
    (e : (a : ℂ) + b*x = c + d*x) : a = c ∧ b = d := by
  have f := congrArg W.σ e
  simp only [map_add,map_mul,map_intCast] at f
  have t : (b : ℂ) = d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr W.ne)
    linear_combination f-e
  rw [t,add_left_inj] at e
  exact ⟨by exact_mod_cast e,by exact_mod_cast t⟩

omit [Fintype (SimpleClass (Center C))] in
theorem move : D z * W.σ x = -x := by
  rw [W.dim]
  linear_combination W.swap + (m : ℂ)*W.prod

include h
omit W [Fintype (SimpleClass (Center C))] in
theorem decomp (p : PivotalStructure C) (i : L) :
    pivotalDimension ℂ p i.rep.1 = (A i : ℂ) + (B i : ℂ)*pivotalDimension ℂ p ρ.rep := by
  simpa only [coeff,Int.cast_natCast] using h.dimension_mass p i.rep.1

omit [Fintype (SimpleClass (Center C))] in
theorem decomp_move (i : L) :
    E i = (A i : ℂ) + ((m*A i - B i : ℤ) : ℂ)*x := by
  dsimp only
  rw [decomp h p i,map_add,map_mul,map_intCast,map_intCast,mul_add,← mul_assoc,
    mul_right_comm _ _ (W.σ x),W.move,show pivotalDimension ℂ p z.rep.1 = _ from W.dim]
  push_cast
  ring

omit [Fintype (SimpleClass (Center C))] in
theorem pair_of_pos (i j : L) (s : E i = D j ∨ E i = -D j) (hi : 0 < A i) :
    A i = A j ∧ m*A i - B i = B j := by
  rw [decomp_move h W i,show D j = _ from decomp h p j] at s
  rcases s with pos|neg
  · exact W.independent pos
  have v : A i = - A j := (W.independent (d := - B j) (c := - A j) (by
    rw [neg,Int.cast_neg,Int.cast_neg]; ring)).1
  have hj := ordinary_nonneg (ρ:=ρ) j
  omega


theorem extreme (sf : Squarefree (m^2*N+4)) (i : L) (hi : 0 < A i) :
    B i = 0 ∨ m*A i-B i = 0 ∨ B i = m*A i-B i := by
  obtain ⟨π,t⟩ := W.signed
  have pos : 0 ≤ m*A i-B i := by
    rw [(W.pair_of_pos h i _ (t i) hi).2]
    exact Int.natCast_nonneg _
  have b : 0 ≤ B i := Int.natCast_nonneg _
  have hn := h.mass_positive
  have a := W.integral i
  have v := W.integral_inv h i
  have l := W.nz z
  have il := grothendieck_character_isIntegral (pivotalCharacter p) (of z.rep.1)
  rw [pivotalCharacter_of] at il
  have ir : IsIntegral ℤ (D z)⁻¹ := by
    rw [← W.inverse]
    exact il.map W.σ.toRingEquiv.toRingHom.toIntAlgHom
  rw [show D z * W.σ (D i) = _ from W.decomp_move h i, show D i = _ from decomp h p i] at a v
  apply ratio_extreme hi b pos hn
  · exact ratio_dvd sf (by positivity) (by ring) W.swap W.prod W.dim l
      (il.mul (v.pow 2)) (ir.mul (a.pow 2))
  · exact ratio_dvd sf (by positivity) (by ring) W.swap W.prod W.dim l
      (il.mul (a.pow 2)) (ir.mul (v.pow 2))

end Column
end Spectrum
end CatLib.IsNearIntegralAt
