/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:49:05 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Cubic

/-! # The sign of each row in the quadratic Galois symmetry -/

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


omit W in
private theorem distinguish {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    (a b : SimpleClass T) (e : ∀ i, R.sMatrix ℂ a i = R.sMatrix ℂ b i)
    (ne : (∑ i, ribbonSimpleDimension R i ^ 2) ≠ 0) : a = b := by
  have o := sMatrix_orthogonality R hm a b
  simp_rw [e] at o
  rw [sMatrix_orthogonality R hm b b,ite_eq_left rfl] at o
  exact of_not_not fun no => ne (o.trans (ite_eq_right no))

omit W in
private theorem symmetry {T : Type*} [Category* T] [BraidedFusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : RibbonStructure T) (hm : R.IsModular ℂ)
    {δ : ℂ} (e : δ^2 = ∑ i, ribbonSimpleDimension R i ^ 2) (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm (SimpleClass T), ∃ t : SimpleClass T → ℂ,
      (∀ a, t a = 1 ∨ t a = -1) ∧ ∀ a i,
        σ (R.sMatrix ℂ a i / δ) = t a * (R.sMatrix ℂ (π a) i / δ) := by
  obtain ⟨π,t,s,q⟩ := ribbon_galois_signed_permutation ℂ R hm e σ
  exact ⟨π,t,s,fun a i => by simpa only [sMatrix_swap R i] using q a i⟩

include h

omit [Fintype (SimpleClass (Center C))] in
private theorem row_sign (j l : L) {t : ℂ} (st : t = 1 ∨ t = -1)
    (eq : E j = t * D l) :
    A j = A l ∧ t = (if A j = 0 then -1 else 1) := by
  have s : E j = D l ∨ E j = -D l := by
    rcases st with e|e <;> simp [eq,e]
  rcases (ordinary_nonneg (ρ:=ρ) j).eq_or_lt with a|a
  · obtain ⟨negj,b⟩ := W.pure h j l s a.symm
    refine ⟨a.symm.trans b.symm,?_⟩
    rw [ite_eq_left a.symm]
    rcases st with e|e
    · rw [e,one_mul,negj,show D j = _ from decomp h p j,show D l = _ from decomp h p l,
        ← a,b] at eq
      have t0 : -B j = B l := (W.independent (a:=0) (b:= -B j) (c:=0) (d:=B l) (by
        push_cast at eq ⊢; linear_combination eq)).2
      have bj : B j = 0 := by dsimp only at *; omega
      exact (W.nz j (by rw [show D j = _ from decomp h p j,← a,bj]; simp)).elim
    exact e
  obtain ⟨same,b⟩ := W.pair_of_pos h j l s a
  refine ⟨same,?_⟩
  rw [ite_eq_right a.ne']
  apply mul_right_cancel₀ (W.nz l)
  rw [← eq,one_mul,W.decomp_move h j,show D l = _ from decomp h p l,b,same]

/-- The Galois permutation exchanges the two exceptional rows. Its
negative signs occur precisely over pure multiples of ρ. -/
theorem signed_rows :
    ∃ π : Equiv.Perm L, π (u) = z ∧ π z = u ∧ (∀ j, A j = A (π j)) ∧
      ∀ j i, D z * W.σ (S j i) = (if A j = 0 then -1 else 1) * S (π j) i := by
  obtain ⟨π,t,s,q⟩ := symmetry (r) (centerRibbon_isModular p W.hs) W.square W.σ.toRingEquiv
  have move (j i : L) : D z * W.σ (S j i) = t j * S (π j) i := by
    have e : W.σ (S j i / G) = t j * (S (π j) i / G) := q j i
    rw [W.quotient,div_mul_eq_mul_div,mul_div_assoc,← map_div₀,e]
    have ng := sphericalGlobalDimension_ne_zero p W.hs
    field_simp
  have sign (j : L) := W.row_sign h j (π j) (s j) (by
    simpa only [sMatrix_swap (r) _ (u),sMatrix_vacuum,
      ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq] using move j (u))
  refine ⟨π,?_,?_,fun j => (sign j).1,fun j i => (move j i).trans (by rw [(sign j).2])⟩
  · apply distinguish (r) (centerRibbon_isModular p W.hs) _ _ _ (W.square.symm.trans_ne
      (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs)))
    intro i
    have au : A (u) = 1 := (W.independent (b:=B (u)) (d:=0) (by
      rw [← decomp h p (u)]; simpa using unit (p:=p) (C:=C))).1
    have e := move (u) i
    rw [(sign (u)).2,au,ite_eq_right one_ne_zero,one_mul,sMatrix_vacuum,
      ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq] at e
    rw [← e,W.row]
  · apply distinguish (r) (centerRibbon_isModular p W.hs) _ _ _ (W.square.symm.trans_ne
      (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs)))
    intro i
    have e := move z i
    rw [(sign z).2,(W.masses h).1,ite_eq_right one_ne_zero,one_mul,W.row,map_mul,
      W.inverse,W.twice h,← mul_assoc,mul_inv_cancel₀ (W.nz z),one_mul] at e
    rw [← e,sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq]

end Column
end Spectrum
end CatLib.IsNearIntegralAt
