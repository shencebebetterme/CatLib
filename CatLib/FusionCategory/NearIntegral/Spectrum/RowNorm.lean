/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:32:51 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SquareMatrix

/-! # Integral distances between fusion rows -/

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
local notation "S" => (r).sMatrix ℂ
local notation "P" => (∑ i : L, weight ρ i)
include W

local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep
local notation "M" => m^2*N
include h

local notation "Z" => fun i j : L =>
  (fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j) : ℤ)
local notation "Y" => fun i j l : L =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep j) (SimpleClass.rep l) : ℤ)
local notation "dual" => fusionDualClass (C:=Center C) ℂ

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem norm_aux {J : Type*} [Fintype J] (w v : J → ℤ) (d e a b c f g : ℤ)
    (h : 0 < d)
    (ww : d * ((∑ l, w l * w l) - 1) = e * (a*b + b*a + c*b*b))
    (wv : d * ((∑ l, w l * v l) - 0) = e * (a*f + b*g + c*b*f))
    (vv : d * ((∑ l, v l * v l) - 1) = e * (g*f + f*g + c*f*f)) :
    ∑ l, (f*w l - b*v l)^2 = f^2 + b^2 := by
  have t (l : J) : (f*w l - b*v l)^2 =
      f^2 * (w l*w l) - 2*f*b * (w l*v l) + b^2 * (v l*v l) := by ring
  simp_rw [t,sum_add_distrib,sum_sub_distrib,← mul_sum]
  apply mul_left_cancel₀ h.ne'
  linear_combination f^2 * ww - 2*f*b * wv + b^2 * vv

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => (U.tensorPreimage (Center.forget C)).centralizer
include mem

theorem row_norm (mass : N * (F : ℤ) = m^2*P)
    (i j : L) (hi : (T).mem i) (hj : (T).mem j) (ne : i ≠ j) :
    ∑ k : L, (B j * Z i k - B i * Z j k)^2 = (B j)^2 + (B i)^2 := by
  have a := W.square_matrix h mem mass i i hi hi
  have b := W.square_matrix h mem mass i j hi hj
  have c := W.square_matrix h mem mass j j hj hj
  rw [ite_eq_left rfl] at a c
  rw [ite_eq_right ne] at b
  exact norm_aux (Z i) (Z j) N (m*P) (A i) (B i) (m*N) (B j) (A j)
    h.mass_positive a b c

theorem row_norm_erase (mass : N * (F : ℤ) = m^2*P)
    (i : L) (hi : (T).mem i) (ne : i ≠ z) :
    ∑ k ∈ univ.erase (u), (m * Z i k - B i * Z z k)^2 = m^2 := by
  have e := W.row_norm h mem mass i z hi (W.generates mem) ne
  have iz : Z i (u) = 0 := by
    dsimp only
    rw [fusionMultiplicity_unit,ite_eq_right]
    intro h0
    exact ne ((fusionDualClass_involutive ℂ).injective (h0.symm.trans W.self_dual.symm))
  have zz : Z z (u) = 1 := by
    dsimp only
    rw [fusionMultiplicity_unit,W.self_dual,ite_eq_left rfl]
  rw [(W.masses h).2,← sum_erase_add _ _ (mem_univ (u)),iz,zz,mul_zero,mul_one,zero_sub,
    neg_sq] at e
  exact add_right_cancel e

end Column
end Spectrum
end CatLib.IsNearIntegralAt
