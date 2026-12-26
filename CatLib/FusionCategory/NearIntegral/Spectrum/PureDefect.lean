/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:58:45 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.PositiveShift
public import CatLib.FusionCategory.NearIntegral.Spectrum.OrdinaryProduct

/-! # The defect of a pure summand in the Galois square -/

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

local notation "Z" => fun i j : L =>
  fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j)
include h


omit [Fintype (SimpleClass (Center C))] in
theorem pure_ne (i : L) (a : A i = 0) : i ≠ u ∧ i ≠ z := by
  have au : A (u) = 1 := (W.independent (b:=B (u)) (d:=0) (by
    rw [← decomp h p (u)];simpa using unit (p:=p) (C:=C))).1
  exact ⟨fun e => one_ne_zero (au.symm.trans (e ▸ a)),
    fun e => one_ne_zero ((W.masses h).1.symm.trans (e ▸ a))⟩

theorem pure_residual (i j : L) (a : A i = 0) :
    (∑ k ∈ (univ.erase (u)).erase z,
        vacuum k * fusionMultiplicity ℂ i.rep k.rep j.rep) +
      (Z i j + if i = j then 1 else 0) = coeff i ρ * coeff j ρ := by
  have zu : z ≠ u := fun e => W.nontrivial (by rw [e]; exact unit (p:=p))
  have gu : fusionMultiplicity ℂ i.rep (u).rep j.rep = if i = j then 1 else 0 :=
    (Linear.homCongr ℂ (Iso.refl j.rep) (whiskerLeftIso i.rep (fusionUnitClassRepIso ℂ) ≪≫
      ρ_ i.rep)).finrank_eq.trans (by simp [simpleClass_hom_finrank,eq_comm])
  have gz : fusionMultiplicity ℂ i.rep z.rep j.rep = Z i j :=
    (Linear.homCongr ℂ (Iso.refl j.rep) (β_ i.rep z.rep)).finrank_eq
  have t := gram_eq_fusion i j
  rw [sum_eq_single_of_mem ρ (mem_univ _)] at t
  · rw [t,← sum_erase_add _ _ (mem_univ (u)),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨zu,mem_univ _⟩),gu,gz,W.vacuum_one,
      vacuum_unit,one_mul,one_mul,add_assoc]
  · intro y _ hy
    have z0 : coeff i y = 0 := of_not_not fun e => (positive_mass h hy e).ne' a
    rw [z0,zero_mul]

theorem pure_bound (i : L) (a : A i = 0) :
    Z z i ^ 2 ≤ F * coeff i ρ ^ 2 := by
  obtain ⟨iu,iz⟩ := W.pure_ne h i a
  refine (W.square_bound h i iu iz).1.trans (Nat.mul_le_mul_left _ ?_)
  have e := W.pure_residual h i i a
  rw [ite_eq_left rfl,← sq] at e
  exact e ▸ Nat.le_add_left _ _

/-- A pure label attaining the bound determines its entire row. -/
theorem pure_equality (i : L) (a : A i = 0) (sat : Z z i ^ 2 = F * coeff i ρ ^ 2) :
    ∀ j : L, F * (Z i j + if i = j then 1 else 0) + Z z i * (if u = j then 1 else 0) =
      Z z i * Z z j := by
  obtain ⟨iu,iz⟩ := W.pure_ne h i a
  obtain ⟨le,eq⟩ := W.square_bound h i iu iz
  apply eq
  refine le_antisymm le ?_
  rw [sat]
  apply Nat.mul_le_mul_left
  have e := W.pure_residual h i i a
  rw [ite_eq_left rfl,← sq] at e
  exact e ▸ Nat.le_add_left _ _

theorem equality_mass (i : L) (iu : i ≠ u) (iz : i ≠ z)
    (sat : Z z i ^ 2 = F * (Z i i + 1)) :
    A i = 0 ∧ (F : ℤ) * B i = g i * m := by
  have eq := (W.square_bound h i iu iz).2 sat
  have e : (F : ℂ) * ((∑ j : L, (Z i j : ℂ) * D j) + D i) +
      (Z z i : ℂ) * D (u) = (Z z i : ℂ) * ∑ j : L, (Z z j : ℂ) * D j := by
    have t := sum_congr (rfl : (univ : Finset L) = univ) fun j _ =>
      congrArg (fun c : ℕ => (c:ℂ) * D j) (eq j)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,
      mul_add,mul_assoc,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,
      ite_true,← mul_sum] at t
    simpa only [mul_add] using t
  have p1 := product_dim (p:=p) (z:=z) i
  have p2 := product_dim (p:=p) (z:=z) z
  simp only [Int.cast_natCast] at p1 p2
  rw [p1,p2,unit (p:=p)] at e
  have ne : D z + 1 ≠ 0 := by
    intro bad
    rw [W.dim] at bad
    have q := W.independent (a:=2) (b:=m) (c:=0) (d:=0) (by push_cast; linear_combination bad)
    exact (by decide : (2:ℤ) ≠ 0) q.1
  have r0 : (F:ℂ) * D i = (Z z i : ℂ) * (D z - 1) := by
    apply mul_left_cancel₀ ne
    linear_combination e
  rw [W.dim,show D i = _ from decomp h p i] at r0
  have w := W.independent (a:=(F:ℤ)*A i) (b:=(F:ℤ)*B i) (c:=0) (d:=g i*m) (by
    push_cast; linear_combination r0)
  exact ⟨(mul_eq_zero.mp w.1).resolve_left (by exact_mod_cast (W.positive h).ne'),w.2⟩

theorem pure_saturation (i : L) (a : A i = 0) (sat : Z z i ^ 2 = F * coeff i ρ ^ 2) :
    (F : ℤ) = m^2 ∧ g i = m * B i := by
  obtain ⟨iu,iz⟩ := W.pure_ne h i a
  have t := W.pure_equality h i a sat i
  rw [ite_eq_left rfl,ite_eq_right iu.symm,mul_zero,add_zero,← sq] at t
  have e := (W.equality_mass h i iu iz t.symm).2
  have nz : B i ≠ 0 := by
    intro e0
    apply W.nz i
    rw [show D i = _ from decomp h p i,a,e0]
    simp
  have q : g i ^ 2 = (F:ℤ) * B i ^ 2 := by dsimp only; exact_mod_cast sat
  have pos : 0 < (F:ℤ) := by exact_mod_cast W.positive h
  have f : (F:ℤ) = m^2 := by
    apply mul_right_cancel₀ (mul_ne_zero pos.ne' (pow_ne_zero 2 nz))
    linear_combination ((F:ℤ)*B i+g i*m)*e + m^2*q
  refine ⟨f,?_⟩
  rw [f] at e
  apply mul_right_cancel₀ W.mp.ne'
  linear_combination -e

/-- If one pure summand attains the square bound, every other vacuum
constituent forces a deficit somewhere on the pure labels. -/
theorem vacuum_defect (i : L) (a : A i = 0) (sat : Z z i ^ 2 = F * coeff i ρ ^ 2)
    (l : L) (v : 0 < vacuum l) (lu : l ≠ u) (lz : l ≠ z) :
    ∃ j : L, A j = 0 ∧ m * vacuum l ≤ B i * (m * B j - g j) := by
  obtain ⟨j,aj,pj⟩ := W.reaches_pure h i l a v
  have t := single_le_sum (f:=fun k : L =>
      vacuum k * fusionMultiplicity ℂ i.rep k.rep j.rep)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨lz,mem_erase.mpr ⟨lu,mem_univ _⟩⟩)
  have e := (Nat.le_mul_of_pos_right (vacuum l) pj).trans t
  have r0 := W.pure_residual h i j a
  have le : vacuum l + (Z i j + if i = j then 1 else 0) ≤ coeff i ρ * coeff j ρ :=
    (Nat.add_le_add_right e _).trans_eq r0
  have w := W.pure_equality h i a sat j
  rw [ite_eq_right (W.pure_ne h j aj).1.symm,mul_zero,add_zero] at w
  let c := Z i j + if i = j then 1 else 0
  have ly : (vacuum l:ℤ) + c ≤ B i * B j := by dsimp only [c]; exact_mod_cast le
  have wy : (F:ℤ) * c = g i * g j := by dsimp only [c]; exact_mod_cast w
  obtain ⟨f,gi⟩ := W.pure_saturation h i a sat
  rw [f,gi,sq,mul_assoc,mul_assoc] at wy
  have wt := mul_left_cancel₀ W.mp.ne' wy
  refine ⟨j,aj,?_⟩
  have wm := mul_le_mul_of_nonneg_left ly W.mp.le
  linear_combination wm - wt

/-- For κ = N a single half-braiding on ρ in z² suffices provided
every pure label misses its maximum multiplicity by at most one. -/
theorem commutative_of_defect (one : m = 1) (i : L) (a : A i = 0)
    (lift : coeff i ρ = 1) (occurs : 0 < Z z i)
    (defect : ∀ j : L, A j = 0 → B j - g j ≤ 1) :
    IsMulCommutative (GrothendieckRing C) := by
  have f := (W.minimal h one).1
  have sat : Z z i ^ 2 = F * coeff i ρ ^ 2 := by
    apply le_antisymm (W.pure_bound h i a)
    rw [f,lift,one_pow,one_mul]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ occurs.ne')
  refine (commutative_iff_multiplicity_free p).mpr fun l => ?_
  rw [vacuum_induction]
  by_cases lu : l = u
  · rw [lu,vacuum_unit]
  by_cases lz : l = z
  · rw [lz,W.vacuum_one]
  by_cases v : 0 < vacuum l
  · obtain ⟨j,aj,t⟩ := W.vacuum_defect h i a sat l v lu lz
    dsimp only at t
    rw [one,lift] at t
    simp only [Nat.cast_one,one_mul] at t
    exact_mod_cast t.trans (defect j aj)
  omega

end Column
end Spectrum
end CatLib.IsNearIntegralAt
