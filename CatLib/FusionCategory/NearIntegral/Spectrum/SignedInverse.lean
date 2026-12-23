/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:28:50 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SignedRows

/-! # Integral inverse of fusion with the Galois partner -/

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


local notation "Z" => fun i j : L =>
  (fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j) : ℤ)

omit W in
private theorem row_aux {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (v j i : SimpleClass T) :
    (∑ l, (fusionMultiplicity ℂ v.rep j.rep l.rep : ℂ) * R.sMatrix ℂ l i) =
      R.sMatrix ℂ v i / ribbonSimpleDimension R i * R.sMatrix ℂ j i := by
  rw [div_mul_eq_mul_div,eq_div_iff (ribbonSimpleDimension_ne_zero R i),sum_mul,
    ← sMatrix_product,sMatrix_swap R i j]

theorem product_row (j i : L) :
    (∑ l : L, (Z j l : ℂ) * S l i) = E i / D i * S j i := by
  simpa only [Int.cast_natCast,W.row,W.dim_eq] using row_aux (r) z j i

variable {π : Equiv.Perm (SimpleClass (Center C))}
    (move : ∀ j i, pivotalDimension ℂ p z.rep.1 *
      W.σ ((ribbonCenterOfSpherical ℂ p W.hs).sMatrix ℂ j i) =
      (if ordinaryMass ρ (SimpleClass.rep j).1 = 0 then -1 else 1) *
        (ribbonCenterOfSpherical ℂ p W.hs).sMatrix ℂ (π j) i)
include move h


theorem inverse_row (j i : L) :
    (∑ l : L, ((s l * Z j l : ℤ) : ℂ) * S (π l) i) =
      D i / E i * ((s j : ℂ) * S (π j) i) := by
  have ms (l : L) : (s l : ℂ) * S (π l) i = D z * W.σ (S l i) := by
    rw [move l i]
    dsimp only
    split_ifs <;> simp
  calc
    _ = D z * W.σ (∑ l : L, (Z j l : ℂ) * S l i) := by
      rw [map_sum,mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Int.cast_mul,mul_right_comm,ms,map_mul,map_intCast]
      ring
    _ = _ := by
      rw [W.product_row,ms,map_mul,map_div₀]
      have nz := W.nz z
      have ns := (map_ne_zero W.σ).mpr (W.nz i)
      dsimp only
      rw [map_mul,W.inverse,W.twice h]
      field_simp

omit h move W in
private theorem extract {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (nz : (∑ i, ribbonSimpleDimension R i ^ 2) ≠ 0)
    (a : SimpleClass T → ℤ) (b : ℤ) (j : SimpleClass T)
    (q : ∀ i, (∑ l, (a l : ℂ) * R.sMatrix ℂ l i) = (b : ℂ) * R.sMatrix ℂ j i)
    (k : SimpleClass T) : a k = if j = k then b else 0 := by
  have w := sum_congr (rfl : (univ : Finset (SimpleClass T)) = univ) fun i _ =>
    congrArg (· * R.sMatrix ℂ (fusionDualClass ℂ k) i) (q i)
  simp only [sum_mul,mul_assoc] at w
  rw [sum_comm] at w
  simp_rw [← mul_sum,sMatrix_orthogonality R hm] at w
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at w
  apply Int.cast_injective (α:=ℂ)
  apply mul_right_cancel₀ nz
  split_ifs with e <;> simpa only [e,ite_true,ite_false,Int.cast_zero,zero_mul] using w

/-- With the signs and permutation of the normalized rows, Z P Z = P,
where Z is fusion with z and P the signed permutation matrix. -/
theorem signed_inverse (j k : L) :
    ∑ l : L, s l * Z j l * Z (π l) k = if π j = k then s j else 0 := by
  refine extract (r) (centerRibbon_isModular p W.hs) (W.square.symm.trans_ne
    (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs)))
    (fun a : L => ∑ l : L, s l * Z j l * Z (π l) a) (s j) (π j) (fun i => ?_) k
  simp only [Int.cast_sum,sum_mul]
  rw [sum_comm]
  simp_rw [Int.cast_mul,mul_assoc,← mul_sum,W.product_row]
  have q := W.inverse_row h move j i
  simp only [Int.cast_mul,mul_assoc] at q
  have nz : E i ≠ 0 := mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr (W.nz i))
  calc
    _ = E i / D i * ∑ l : L, (s l : ℂ) * ((Z j l : ℂ) * S (π l) i) := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    _ = _ := by rw [q,← mul_assoc,div_mul_div_cancel₀ (W.nz i),div_self nz,one_mul]


/-- Off the signed diagonal, pure and nonpure paths have exactly the
same total multiplicity. -/
theorem path_balance (j k : L) (ne : π j ≠ k) :
    (∑ l : L, if A l = 0 then Z j l * Z (π l) k else 0) =
    ∑ l : L, if A l = 0 then 0 else Z j l * Z (π l) k := by
  have eq := W.signed_inverse h move j k
  rw [ite_eq_right ne] at eq
  apply Eq.symm
  rw [← sub_eq_zero,← sum_sub_distrib]
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun l _ => ?_
  dsimp only
  split_ifs <;> ring

theorem pure_path {j k l : L} (ne : π j ≠ k) (pos : 0 < A l)
    (a : 0 < Z j l) (b : 0 < Z (π l) k) :
    ∃ t : L, A t = 0 ∧ 0 < Z j t ∧ 0 < Z (π t) k := by
  have q : 0 < ∑ i : L, if A i = 0 then Z j i * Z (π i) k else 0 := by
    rw [W.path_balance h move j k ne]
    refine sum_pos' (fun i _ => ?_) ⟨l,mem_univ _,?_⟩
    · split_ifs
      · exact le_rfl
      exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    rw [ite_eq_right pos.ne']
    exact mul_pos a b
  obtain ⟨t,_,p₁⟩ := (sum_pos_iff_of_nonneg (fun i _ => by
    split_ifs
    · exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    exact le_rfl)).mp q
  split_ifs at p₁ with at₁
  · exact ⟨t,at₁,pos_of_mul_pos_left p₁ (Int.natCast_nonneg _),
      pos_of_mul_pos_right p₁ (Int.natCast_nonneg _)⟩
  exact (lt_irrefl _ p₁).elim

omit move in
/-- Every nonunit summand of z² occurs in z times the Galois
translate of some pure summand of z². One permutation works for all k. -/
theorem square_paths :
    ∃ e : Equiv.Perm L, (∀ i, A i = A (e i)) ∧
      ∀ k : L, k ≠ u → 0 < g k →
        ∃ t : L, A t = 0 ∧ 0 < g t ∧ 0 < Z (e t) k := by
  obtain ⟨e,eu,ez,ae,w⟩ := W.signed_rows h
  refine ⟨e,ae,fun k ne pos => ?_⟩
  have au : A (u) = 1 := (W.independent (b:=B (u)) (d:=0) (by
    rw [← decomp h p (u)]; simpa using unit (p:=p) (C:=C))).1
  refine W.pure_path h w (j:=z) (l:=u) (by rw [ez]; exact ne.symm)
    (by rw [au];exact zero_lt_one) ?_ (by rw [eu];exact pos)
  dsimp only
  rw [fusionMultiplicity_unit,W.self_dual,ite_eq_left rfl]
  exact zero_lt_one

end Column
end Spectrum
end CatLib.IsNearIntegralAt
