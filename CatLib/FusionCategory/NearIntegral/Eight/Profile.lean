/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:44:53 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Coordinates

/-! # The coefficient equation for the central ordinary part of the repeated summand -/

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

local notation "U" => centralInductionObj ℂ (𝟙_ C)

local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C:=C)
local notation "S" => inducedUnitSupport (C:=C)

namespace Eight
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1

namespace Pattern
variable {p} (P : Pattern (ρ:=ρ) p)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "T" => univ.erase ρ
open scoped ComplexConjugate


abbrev y (l : I) : ℤ := Module.finrank ℂ (l.rep ⟶ P.Y)
def ordinaryPart : K := ∑ l ∈ T, P.y l • of l.rep

include h in
theorem ordinary_central (l : I) : of l.rep * P.ordinaryPart = P.ordinaryPart * of l.rep := by
  have e : of P.Y = P.ordinaryPart + P.y ρ • of ρ.rep := by
    conv_lhs => rw [of_eq_sum_simples ℂ,← sum_erase_add _ _ (mem_univ ρ)]
    rfl
  by_cases hl : l = ρ
  · subst l
    rw [ordinaryPart,mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm,smul_mul_assoc,h.exceptional_commutes]
  have z : of P.Y * of l.rep = of l.rep * of P.Y := by
    rw [← of_tensor,← of_tensor]; exact of_iso (P.central l hl).some
  rw [e,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h.exceptional_commutes] at z
  exact add_right_cancel z.symm

theorem ordinary_coord (l : I) (hl : l ≠ ρ) : (simpleBasis ℂ).repr P.ordinaryPart l = P.y l := by
  simp only [ordinaryPart,← simpleBasis_apply ℂ,map_sum,map_zsmul,Finsupp.finsetSum_apply,
    Module.Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
  letI : Nonempty I := ⟨l⟩
  simp [hl]

theorem ordinary_dim (φ : K →+* ℂ) (e : ∀ l : I, l ≠ ρ → φ (of l.rep) = (n l : ℂ)) :
    φ P.ordinaryPart = P.t := by
  rw [← P.mass,ordinaryMass,ordinaryPart,map_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [zsmul_eq_mul,map_mul,map_intCast,e i (mem_erase.mp hi).1,Int.cast_mul]

omit [Fintype (SimpleClass (Center C))] [Fintype (SimpleClass C)] in
theorem unit_class : of (u).rep = 1 := (of_iso (fusionUnitClassRepIso ℂ)).trans of_unit

omit [Fintype (SimpleClass (Center C))] in
include h in
theorem unit_data : (u) ≠ ρ ∧ n (u) = 1 := by
  have hu : (u) ≠ ρ := by
    obtain ⟨R,w⟩ := h
    exact (w _).mp R.unit
  have e : fusionFPDim ℂ (u).rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  rw [h.fusion_natural hu] at e
  exact ⟨hu,by dsimp only; exact_mod_cast e⟩

omit [Fintype (SimpleClass (Center C))] in
theorem unit_coeff (l : I) :
    (simpleBasis ℂ).repr (1 : K) l = if l = (u) then 1 else 0 := by
  rw [← unit_class,← simpleBasis_apply ℂ,Module.Basis.repr_self,Finsupp.single_apply]
  simp [eq_comm]

include h in
theorem profile (hs : p.IsSpherical) :
    let m := P.χ P.ordinaryPart
    let r := P.ξ P.ordinaryPart
    ∀ l : I, l ≠ ρ → l ≠ u →
      let d := (n l : ℂ)
      let a := conj (P.χ (of l.rep))
      let b := conj (P.ξ (of l.rep))
      2 * (P.t : ℂ) * N * P.y l =
        2 * P.t * (P.t * d + P.b * m * a + P.c * r * b) +
        (P.t + P.b * m + P.c * r) * (d + P.b * a + P.c * b) := by
  obtain ⟨s,r,sr⟩ := vacuum_retract P.i (by rw [P.two]; decide)
  obtain ⟨α,w⟩ := central_scalar p P.ordinaryPart (P.ordinary_central h) _ s r sr
  have e := P.formula hs P.ordinaryPart P.t α w (by
    rw [P.ordinary_dim _ (fun i hi => (P.pair.agree i hi).1),
      P.ordinary_dim _ (fun i hi => (P.pair.agree i hi).2)]
    linear_combination (P.t : ℂ) * P.pair.total)
  obtain ⟨hu,du⟩ := unit_data h
  have z := e _ hu
  have ny : P.y (u) = 0 := by
    have t := P.bound _ hu
    unfold y
    dsimp only at du
    omega
  rw [P.ordinary_coord _ hu,ny,unit_coeff,ite_eq_left rfl,du,unit_class,map_one,map_one,
    map_one,map_one,Int.cast_zero,Int.cast_one] at z
  have a : 2 * P.t * α = -((P.t : ℂ) + P.b * P.χ P.ordinaryPart + P.c * P.ξ P.ordinaryPart) := by
    have q : 1 + 2 * (P.t : ℂ) + P.b + P.c = (N : ℂ) := by exact_mod_cast P.total hs
    linear_combination -z + α * q
  intro m r' l hl nu
  have f := e l hl
  rw [P.ordinary_coord _ hl,unit_coeff,ite_eq_right nu,Int.cast_zero,mul_zero,sub_zero] at f
  dsimp only [m,r']
  linear_combination 2 * (P.t : ℂ) * f -
    ((n l : ℂ) + P.b * conj (P.χ (of l.rep)) + P.c * conj (P.ξ (of l.rep))) * a

end Pattern
end Eight

end CatLib.IsNearIntegralAt
