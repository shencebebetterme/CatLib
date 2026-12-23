/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:50:16 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SignedRows

/-! # Signed overlap of the tensor square with its Galois translate -/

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


local notation "s" => fun j : L => if A j = 0 then (-1 : ℤ) else 1

omit W in
private theorem product_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (v i : SimpleClass T) :
    (∑ j, (fusionMultiplicity ℂ v.rep v.rep j.rep : ℂ) * R.sMatrix ℂ j i) =
      R.sMatrix ℂ v i ^ 2 / ribbonSimpleDimension R i := by
  rw [eq_div_iff (ribbonSimpleDimension_ne_zero R i), sum_mul, ← sMatrix_product,
    sMatrix_swap R i v, sq]

theorem square_row (i : L) : (∑ j : L, (g j : ℂ) * S j i) = E i ^ 2 / D i := by
  simpa only [Int.cast_natCast,W.row,W.dim_eq] using product_aux (r) z i

variable {π : Equiv.Perm (SimpleClass (Center C))}
    (move : ∀ j i, pivotalDimension ℂ p z.rep.1 *
      W.σ ((ribbonCenterOfSpherical ℂ p W.hs).sMatrix ℂ j i) =
      (if ordinaryMass ρ (SimpleClass.rep j).1 = 0 then -1 else 1) *
        (ribbonCenterOfSpherical ℂ p W.hs).sMatrix ℂ (π j) i)
include move h

omit move h W in
private theorem scalar_move {J : Type*} [Fintype J] (a b : J → ℤ) (R : J → ℂ)
    (e : Equiv.Perm J) (σ : ℂ ≃ₐ[ℚ] ℂ) (d l : ℂ)
    (nd : d ≠ 0) (nl : l ≠ 0) (inv : σ l = l⁻¹) (two : σ (σ d) = d)
    (q : ∀ j, l * σ (R j) = (if a j = 0 then -1 else 1) * R (e j))
    (eq : (∑ j, (b j : ℂ) * R j) = (l*σ d)^2/d) :
    ∑ j, (((if a j = 0 then -1 else 1):ℤ):ℂ) * (b j:ℂ) * R (e j) = d^2/(l*σ d) := by
  calc
    _ = l * σ (∑ j, (b j : ℂ)*R j) := by
      rw [map_sum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul,map_intCast,mul_left_comm l (b j : ℂ),q j]
      split_ifs <;> push_cast <;> ring
    _ = _ := by
      rw [eq,map_div₀,map_pow,map_mul,inv,two]
      have ni := (map_ne_zero σ).mpr nd
      field_simp

theorem reverse_square_row (i : L) :
    (∑ j : L, (s j : ℂ) * (g j : ℂ) * S (π j) i) = D i ^ 2 / E i :=
  scalar_move (A) (g) (fun j => S j i) π W.σ (D i) (D z) (W.nz i) (W.nz z)
    W.inverse (W.twice h i) (fun j => move j i) (W.square_row i)

omit move h W in
private theorem pair_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (v : SimpleClass T) (sd : fusionDualClass ℂ v = v)
    (ne : v ≠ fusionUnitClass ℂ) (π' : Equiv.Perm (SimpleClass T)) (a : SimpleClass T → ℂ)
    (rev : ∀ i, (∑ j, a j * R.sMatrix ℂ (π' j) i) =
      ribbonSimpleDimension R i ^ 2 / R.sMatrix ℂ v i)
    (nz : ∀ i, R.sMatrix ℂ v i ≠ 0) :
    (∑ i, ribbonSimpleDimension R i ^ 2) *
      (∑ j, a j * (fusionMultiplicity ℂ v.rep v.rep (π' j).rep : ℂ)) = 0 := by
  have o := sMatrix_orthogonality R hm (fusionUnitClass ℂ) v
  rw [sd,ite_eq_right ne.symm] at o
  simp only [sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension] at o
  rw [mul_sum]
  simp_rw [mul_left_comm (∑ i, ribbonSimpleDimension R i ^ 2) (a _),
    categorical_verlinde R hm v v,mul_sum]
  rw [sum_comm,← o]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = (∑ j, a j * R.sMatrix ℂ (π' j) (fusionDualClass ℂ i)) *
        (R.sMatrix ℂ v i ^ 2 / ribbonSimpleDimension R i) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sMatrix_move_dual_over ℂ R hm]
      ring
    _ = _ := by
      rw [rev,ribbonSimpleDimension_dual R,← sMatrix_move_dual_over ℂ R hm,sd]
      field_simp [nz i,ribbonSimpleDimension_ne_zero R i]

/-- In the overlap of z² with its Galois translate, the pure exceptional
constituents cancel the entire contribution of the other constituents. -/
theorem signed_overlap : ∑ j : L, s j * g j * g (π j) = 0 := by
  have e := pair_aux (r) (centerRibbon_isModular p W.hs) z W.self_dual
    (fun eq => W.nontrivial (by rw [eq];exact unit (p:=p))) π
    (fun j => (s j : ℂ) * (g j : ℂ))
    (fun i => by rw [W.dim_eq,W.row]; exact W.reverse_square_row h move i)
    (fun i => by rw [W.row]; exact mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr (W.nz i)))
  rw [← W.square] at e
  have q := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs))
  apply Int.cast_injective (α:=ℂ)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_zero] at q ⊢
  exact q

end Column
end Spectrum
end CatLib.IsNearIntegralAt
