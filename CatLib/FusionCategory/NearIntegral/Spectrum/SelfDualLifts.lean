/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:53:44 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SelfDualMass
public import CatLib.FusionCategory.NearIntegral.Spectrum.LiftTest
public import CatLib.FusionCategory.NearIntegral.Spectrum.Quotient
public import CatLib.FusionCategory.NearIntegral.Squarefree

/-! # Ordinary liftability from the self-dual simples of the center -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 215000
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

local notation "dual" => fusionDualClass (C:=Center C) ℂ
local notation "S" => (r).sMatrix ℂ
local notation "g" => fun j : L => (fusionMultiplicity ℂ z.rep z.rep (SimpleClass.rep j) : ℤ)
local notation "H" => Module.finrank ℂ (z.rep ⊗ z.rep ⟶ z.rep ⊗ z.rep)
local notation "sign" => fun j : L => if A j = 0 then (-1:ℤ) else 1


local notation "Y" => (univ.filter fun j : L => dual j = j)
local notation "X" => (univ.filter fun j : L => dual j = j ∧ A j = 0)
local notation "K" => fun i : L => traceValue N m (A i) (B i)
include W h

theorem selfdual_lifts_iff (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (odd : Odd (κ:ℤ)) :
    (∀ i : I, i ≠ ρ → ∃ Z : Center C, Nonempty (i.rep ≅ Z.1)) ↔
      ((Y).card:ℤ) = N + 3 := by
  have one := (W.odd_parameter h odd).1
  have f := (W.minimal h one).1
  have gap := W.endpoints_iff h
  have sc : m^2*N = N := by rw [one,one_pow,one_mul]
  rw [sc,f,Nat.cast_one,mul_one,W.selfdual_count h odd,show 1+(N+2) = N+3 by ring] at gap
  rw [← gap]
  constructor
  · intro lift i
    obtain ⟨π,s⟩ := W.signed
    rcases W.trace_range h i _ (s i) with e|e
    · exact Or.inr (e.2.trans sc)
    rcases e.2 with a|a
    · exact Or.inl a
    left
    by_contra nz
    have kp := lt_of_le_of_ne (W.trace_nonneg h i) (Ne.symm nz)
    have exists_y : ∃ y : I, y ≠ ρ ∧ coeff i y ≠ 0 := by
      by_contra! none
      have zero : A i = 0 := sum_eq_zero fun j hj =>
        mul_eq_zero_of_left (Int.natCast_eq_zero.mpr (none j (mem_erase.mp hj).1)) _
      exact nz (by dsimp only [traceValue]; rw [ite_eq_left zero])
    obtain ⟨y,hy,e⟩ := exists_y
    exact (W.lift_criterion h irr one y hy).mp (lift y hy) i e ⟨kp,a.1.trans_eq sc⟩
  intro gap y hy
  apply (W.lift_criterion h irr one y hy).mpr
  intro i _ t
  exact (gap i).elim t.1.ne' t.2.ne

theorem selfdual_pure_odd (odd : Odd (κ:ℤ)) (i : L) (a : A i = 0) : Odd (B i) := by
  have om := Int.odd_mul.mp (W.k ▸ odd : Odd (m*N))
  have q : Odd (N*(m^2*N+4)) :=
    om.2.mul ((((om.1.pow («n»:=2)).mul om.2)).add_even (by decide))
  apply Int.not_even_iff_odd.mp
  intro even
  exact (Int.not_even_iff_odd.mpr q) (even_iff_two_dvd.mpr
    ((even_iff_two_dvd.mp even).trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
      (W.pure_dvd h i a))))

omit h W [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem sum_ones {α : Type*} (s : Finset α) (f : α → ℕ)
    (pos : ∀ i ∈ s, Odd (f i:ℤ)) :
    (s.card:ℤ) = ∑ i ∈ s, (f i:ℤ) ↔ ∀ i ∈ s, f i = 1 := by
  have le (i : α) (hi : i ∈ s) : (1:ℤ) ≤ f i := by
    obtain ⟨k,hk⟩ := pos i hi
    omega
  have c : (s.card:ℤ) = ∑ _i ∈ s, (1:ℤ) := by simp
  rw [c,sum_eq_sum_iff_of_le le]
  exact forall_congr' fun j => forall_congr' fun _ => by omega

theorem pure_simple_iff (odd : Odd (κ:ℤ)) :
    ((Y).card:ℤ) = N + 3 ↔ ∀ i ∈ X, coeff i ρ = 1 := by
  rw [W.half_selfdual h odd,← W.selfdual_mass h odd,mul_right_inj' (by decide : (2:ℤ) ≠ 0)]
  exact sum_ones X (fun j => coeff j ρ) fun i hi =>
    W.selfdual_pure_odd h odd i (mem_filter.mp hi).2.2

end Column
end Spectrum

include h
local notation "sdSet" => (univ.filter fun j : L => fusionDualClass ℂ j = j)
local notation "pureSD" => (univ.filter fun j : L =>
  fusionDualClass ℂ j = j ∧ ordinaryMass ρ j.rep.1 = 0)

/-- An intrinsic count and multiplicity test in odd exceptional multiplicity. -/
theorem selfdual_lift_test (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (odd : Odd (κ:ℤ)) :
    ((sdSet).card:ℤ) = 2*((pureSD).card:ℤ) ∧
    2 * (∑ i ∈ pureSD, (coeff i ρ:ℤ)) = N + 3 ∧
    ((∀ i : I, i ≠ ρ → ∃ Z : Center C, Nonempty (i.rep ≅ Z.1)) ↔ ((sdSet).card:ℤ) = N+3) ∧
    (((sdSet).card:ℤ) = N+3 ↔ ∀ i ∈ pureSD, coeff i ρ = 1) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := Spectrum.exists_column h hs irr (m:=1)
    ((h.odd_multiplicity irr odd).1.trans (one_mul _).symm)
  exact ⟨W.half_selfdual h odd,W.selfdual_mass h odd,W.selfdual_lifts_iff h irr odd,
    W.pure_simple_iff h odd⟩

theorem commutative_of_selfdual_count (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (odd : Odd (κ:ℤ)) (large : N+6 ≤ 2*((sdSet).card:ℤ)) :
    IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := Spectrum.exists_column h hs irr (m:=1)
    ((h.odd_multiplicity irr odd).1.trans (one_mul _).symm)
  apply W.commutative_of_fourth h irr
  rw [W.selfdual_count h odd,(W.minimal h rfl).1,Nat.cast_one,one_pow,one_mul,one_mul]
  omega

end CatLib.IsNearIntegralAt
