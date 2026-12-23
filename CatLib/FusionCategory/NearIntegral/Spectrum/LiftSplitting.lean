/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:06:35 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Conductor
public import CatLib.FusionCategory.MugerTwist
public import CatLib.FusionCategory.MugerRibbonSplitting

/-! # Nondegeneracy of the ordinary lifts at a sharp odd conductor -/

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
local notation "T" => twistScalar ℂ (r)
local notation "Q" => (N*(m^2*N+4) : ℤ)
open QuadraticCharacter
variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "F" => U.tensorPreimage (Center.forget C)
include W mem

theorem lifts_nondegenerate {d : ℕ} {s : ℤ} (sf : Squarefree d)
    (sq : Q = d*s^2) (sharp : m^2*(fundamentalDiscriminant d:ℤ) = Q)
    (odd : Odd (fundamentalDiscriminant d)) : IsMugerNondegenerate (F).Category := by
  have h : IsNearIntegralAt ℂ ρ := ⟨U,mem⟩
  apply (F).nondegenerate_of_twist_sq (r)
  intro i hi fix
  by_contra iu
  have b : B i = 0 := by dsimp only; exact_mod_cast (preimage mem i).mp hi
  have iz : i ≠ z := fun e => W.mp.ne' ((W.masses h).2.symm.trans (e ▸ b))
  have eq := W.balanced_of_coprime_twist h sf sq sharp iu iz (Nat.coprime_two_right.mpr odd) fix
  rw [b,mul_zero] at eq
  have a := (mul_eq_zero.mp eq.symm).resolve_left W.mp.ne'
  apply W.nz i
  rw [show D i = _ from decomp h p i,a,b]; simp

theorem lifts_squarefree (sf : Squarefree Q) : IsMugerNondegenerate (F).Category := by
  have h : IsNearIntegralAt ℂ ρ := ⟨U,mem⟩
  have np := h.mass_positive
  have qp : 0 < Q := by positivity
  have e := Int.natAbs_of_nonneg qp.le
  have sq : Q = ((Q).natAbs:ℤ) * 1^2 := by rw [e]; ring
  have nat := Int.squarefree_natAbs.mpr sf
  have a := (W.conductor_bounds h nat sq).1
  have one := W.multiplier_one h sf
  have mod4 : (Q).natAbs % 4 = 1 := by
    by_contra ne
    rw [fundamentalDiscriminant,ite_eq_right ne,Nat.cast_mul,e,Nat.cast_ofNat,
      show m^2 = 1 by rw [one,one_pow],one_mul] at a
    rw [show m^2 = 1 by rw [one,one_pow]] at qp
    omega
  apply W.lifts_nondegenerate mem nat sq
  · rw [fundamentalDiscriminant,ite_eq_left mod4,e,show m^2 = 1 by rw [one,one_pow],one_mul]
  rw [fundamentalDiscriminant,ite_eq_left mod4,Nat.odd_iff]
  omega

end Column
end Spectrum

open Spectrum
variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "F" => U.tensorPreimage (Center.forget C)

include mem
theorem nondegenerate_lifts_of_squarefree
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (sf : Squarefree ((κ : ℤ)^2+4*N)) :
    IsMugerNondegenerate (F).Category := by
  have h : IsNearIntegralAt ℂ ρ := ⟨U,mem⟩
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,km⟩ := h.mass_dvd_kappa irr
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr (m:=m) (km.trans (mul_comm _ _))
  rw [km,show (N*m)^2+4*N=N*(m^2*N+4) by ring] at sf
  exact W.lifts_squarefree mem sf

end CatLib.IsNearIntegralAt

namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
open scoped Classical
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding centerRigid fusionCategory_center FusionCategory.center
  BraidedFusionCategory.ofExisting
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))] {ρ : SimpleClass C} {U : ClosedSimpleClasses ℂ C}
    (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "F" => U.tensorPreimage (Center.forget C)
local notation "n" => (fun i : SimpleClass C => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ Finset.univ.erase ρ, n i ^ 2 : ℤ)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep

include mem in
theorem lift_splitting (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (sf : Squarefree ((κ : ℤ)^2+4*N)) (r : RibbonStructure (Center C)) :
    ∃ t : RibbonStructure (FusionProduct ℂ (F).Category (F).centralizer.Category),
      RibbonStructure.EquivalentOver ℂ r t := by
  obtain ⟨t,_,e⟩ := (F).mugerRibbonSplitting (nondegenerate_lifts_of_squarefree mem irr sf) r
  exact ⟨t,e⟩

end CatLib.IsNearIntegralAt
