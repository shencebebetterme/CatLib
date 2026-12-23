/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:59:08 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Conductor
public import CatLib.FusionCategory.NearIntegral.Odd

/-! # The exceptional Frobenius–Schur sign at odd ordinary dimension -/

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

attribute [local instance] ClosedSimpleClasses.fusionCategory
local notation "w" => fusionUnitClass (C:=C) ℂ
include h

omit [Fintype (SimpleClass (Center C))] in
theorem ordinary_indicator_zero (odd : Odd N) (i : I) (hi : i ≠ ρ) (ne : i ≠ w) :
    secondIndicator p i.rep = 0 := by
  have o : Odd (N).toNat := by
    rw [← Int.odd_coe_nat,Int.toNat_of_nonneg h.mass_positive.le]
    exact odd
  obtain ⟨U,mem⟩ := h
  let := SimpleClass.fintype ℂ U.Category
  obtain ⟨D,_⟩ := OddDimension.data (C:=U.Category) o (complement_size mem).1
  obtain ⟨j,hit⟩ := U.simpleEquiv.surjective ⟨i,(mem i).mpr hi⟩
  have label : (U.simpleEquiv j).1 = i := congrArg Subtype.val hit
  have nj : j ≠ fusionUnitClass ℂ := fun e => ne (by rw [← label,e,U.unit_label])
  have e := U.underlyingRepIso j
  rw [label] at e
  rw [secondIndicator_iso p e]
  let := U.simple_underlying j.rep
  apply secondIndicator_of_not_selfDual
  rintro ⟨f⟩
  have t : j.rep ≅ (j.repᘁ : U.Category) := U.property.ι.preimageIso f
  let := simple_rightDual ℂ j.rep
  have sd := SimpleClass.of_eq_iff.mpr (show Nonempty (j.repᘁ ≅ j.rep) from ⟨t.symm⟩)
  exact D.nonselfdual j nj (sd.trans (SimpleClass.of_rep _))

omit [Fintype (SimpleClass (Center C))] in
theorem ordinary_indicator (odd : Odd N) :
    ∑ j ∈ univ.erase ρ, (n j : ℂ) * secondIndicator p j.rep = 1 := by
  have hu : (w) ≠ ρ := by
    obtain ⟨U,b⟩ := h
    exact (b _).mp U.unit
  have e : fusionFPDim ℂ (w).rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  rw [h.fusion_natural hu] at e
  have one : n (w) = 1 := by dsimp only; exact_mod_cast e
  rw [sum_eq_single_of_mem (w) (mem_erase.mpr ⟨hu,mem_univ _⟩)]
  · rw [one,Int.cast_one,one_mul,secondIndicator_iso p (fusionUnitClassRepIso ℂ),secondIndicator_unit]
  intro j hj ne
  rw [h.ordinary_indicator_zero p odd j (mem_erase.mp hj).1 ne,mul_zero]

open Spectrum

omit [Fintype (SimpleClass (Center C))] in
theorem exceptional_sign_bound (odd : Odd N) (hs : p.IsSpherical)
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) {d : ℕ} {s : ℤ} (sf : Squarefree d)
    (sq : (κ:ℤ)^2+4*N = d*s^2) (neg : secondIndicator p ρ.rep = -1)
    {a : ℕ} (oa : Odd a) (dvd : a ∣ d) :
    (m+2)^2 * (a:ℤ) ≤ (κ:ℤ)^2+4*N := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  have eq : N*(m^2*N+4) = (κ:ℤ)^2+4*N := by rw [km]; ring
  have bd := (W.conductor_bounds h sf (eq.trans sq)).2 a oa dvd
  rw [h.ordinary_indicator p odd,neg,mul_one,
    show (2:ℂ)*(-1)-m = -((m:ℂ)+2) by ring,norm_neg,
    show (m:ℂ)+2 = ((m+2:ℤ):ℂ) by push_cast; rfl,Complex.norm_intCast,sq_abs,eq] at bd
  exact_mod_cast bd

omit [Fintype (SimpleClass (Center C))] in
theorem exceptional_indicator_one (odd : Odd N) (hs : p.IsSpherical)
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) {d : ℕ} {s : ℤ} (sf : Squarefree d)
    (sq : (κ:ℤ)^2+4*N = d*s^2) {a : ℕ} (oa : Odd a) (dvd : a ∣ d)
    (small : (κ:ℤ)^2+4*N < (m+2)^2 * (a:ℤ)) : secondIndicator p ρ.rep = 1 := by
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  have e : ρ.rep ≅ (ρ.repᘁ : C) := eqToIso (congrArg SimpleClass.rep sd.symm) ≪≫
    @SimpleClass.repOfIso _ _ _ (ρ.repᘁ : C) (simple_rightDual ℂ ρ.rep)
  exact (secondIndicator_selfDual p _ e).resolve_right fun neg =>
    small.not_ge (h.exceptional_sign_bound p odd hs irr km sf sq neg oa dvd)

theorem exact_lift_count (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (sf : Squarefree ((κ : ℤ)^2+4*N)) :
    2*((univ.filter fun i : L => Nonempty (ρ.rep ≅ i.rep.1)).card : ℤ) = N*(N+3) :=
  h.exceptional_lift_count_minimal irr (h.kappa_of_squarefree_discriminant irr sf) sf

end CatLib.IsNearIntegralAt
