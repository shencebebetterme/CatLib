/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:07:53 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.DimensionCoordinates

/-! # Self-dual columns distinguished by duality and parity -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

local notation "δ" => fusionDualClass (C:=C) ℂ

/-- A duality-invariant algebraic-integer sum of minus one cannot
be supported on pairs of distinct simples. -/
theorem self_dual_witness (v : I → ℂ) (int : ∀ i, IsIntegral ℤ (v i))
    (inv : ∀ i, v (δ i) = v i) (sum : ∑ i : Nonunit C, v i.val = -1) :
    ∃ i : I, i ≠ o ∧ δ i = i ∧ v i ≠ 0 := by
  by_contra! no
  let e := Fintype.equivFin (SimpleClass C)
  let w (i : I) := if e i < e (δ i) then v i else 0
  have pair (i : I) (hi : i ≠ o) : w i + w (δ i) = v i := by
    dsimp only [w]
    rw [fusionDualClass_involutive ℂ i,inv]
    rcases lt_trichotomy (e i) (e (δ i)) with h|h|h
    · rw [ite_eq_left h,ite_eq_right h.not_gt,add_zero]
    · rw [no i hi (e.injective h).symm]
      simp
    · rw [ite_eq_right h.not_gt,ite_eq_left h,zero_add]
  have z : w o = 0 := by simp [w,fusionDualClass_unit]
  have twice : 2*(∑ i, w i) = -1 := by
    rw [two_mul]
    conv_lhs => rhs; rw [← Equiv.sum_comp ((fusionDualClass_involutive (C:=C) ℂ).toPerm _)]
    change (∑ i, w i) + (∑ i, w (δ i)) = -1
    rw [← Finset.sum_add_distrib,Fintype.sum_eq_add_sum_subtype_ne _ (o),
      fusionDualClass_unit,z,zero_add,zero_add,← sum]
    exact Finset.sum_congr rfl fun i _ => pair _ i.property
  have wi : IsIntegral ℤ (∑ i, w i) := by
    refine IsIntegral.sum _ fun i _ => ?_
    unfold w
    split
    · exact int i
    · exact isIntegral_zero
  have half : ∑ i, w i = -1/2 := by linear_combination twice / 2
  obtain ⟨a,ha⟩ := integer_of_fixed_complex wi (by intro σ; rw [half,map_div₀,map_neg,map_one,map_ofNat])
  rw [← ha] at twice
  have : 2*a = -1 := by exact_mod_cast twice
  omega



theorem self_dual_support {χ : R} (ne : χ ≠ d)
    (real : ∀ i : I, conj (χ (of i.rep)) = χ (of i.rep)) :
    ∃ i : I, i ≠ o ∧ δ i = i ∧ χ (of i.rep) ≠ 0 := by
  let v (i : I) := χ (of i.rep) * d (of i.rep)
  have inv (i : I) : v (δ i) = v i := by
    dsimp only [v]
    rw [character_dualClass_eq_conjugate,character_dualClass_eq_conjugate,real,perron_entry,Complex.conj_ofReal]
  have sum : ∑ i : Nonunit C, v i.val = -1 := by
    have h := cross_character χ d
    rw [ite_eq_right ne,Fintype.sum_eq_add_sum_subtype_ne _ (o),row_unit,row_unit] at h
    simp only [perron_entry,Complex.conj_ofReal,map_one,one_mul] at h
    simp only [v,perron_entry]
    linear_combination h
  obtain ⟨i,a,b,g⟩ := self_dual_witness v (fun _ =>
    (grothendieck_character_isIntegral _ _).mul (grothendieck_character_isIntegral _ _)) inv sum
  exact ⟨i,a,b,left_ne_zero_of_mul g⟩

theorem integer_norm {χ : R} {f : ℕ} (h : dualCodegree χ = f)
    (z : I → ℤ) (hz : ∀ i : I, χ (of i.rep) = z i) :
    ∑ i : Nonunit C, z i.val ^2 = (f:ℤ)-1 := by
  have e := cross_character χ χ
  rw [ite_eq_left rfl,h,Fintype.sum_eq_add_sum_subtype_ne _ (o),row_unit] at e
  simp only [hz,map_intCast,map_one,←pow_two] at e
  have a : 1 + ∑ i : Nonunit C, z i.val ^2 = (f:ℤ) := by exact_mod_cast e
  omega


namespace Frame
variable (S : Frame C)

include S in
theorem self_dual_nonunit : ∃ i : I, i ≠ o ∧ δ i = i := by
  obtain ⟨i,hi,eq,_⟩ := self_dual_support S.distinct
    (fun i => by rw [S.other_entry,Complex.conj_ofReal])
  exact ⟨i,hi,eq⟩

include S in
theorem self_dual_zero {χ : R} (h : dualCodegree χ = 4)
    (z : I → ℤ) (hz : ∀ i : I, χ (of i.rep) = z i) :
    ∃ i : I, i ≠ o ∧ δ i = i ∧ z i = 0 := by
  have r : ∑ i : Nonunit C, z i.val ^2 = 3 := by
    simpa using integer_norm (f:=4) (by simpa using h) z hz
  let v (i : I) := χ (of i.rep)^2-1
  have inv (i : I) : v (δ i) = v i := by
    dsimp only [v]
    rw [character_dualClass_eq_conjugate,hz,map_intCast]
  have sum : ∑ i : Nonunit C, v i.val = -1 := by
    simp only [v,hz,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      S.nonunit_card,nsmul_eq_mul]
    have a : ∑ i : Nonunit C, (z i.val:ℂ)^2 = 3 := by exact_mod_cast r
    rw [a]; norm_num
  obtain ⟨i,a,b,g⟩ := self_dual_witness v (fun _ =>
    ((grothendieck_character_isIntegral _ _).pow 2).sub isIntegral_one) inv sum
  have sm : z i ^2 ≤ 3 := by
    rw [← r]
    exact Finset.single_le_sum (f:=fun j : Nonunit C => z j.val ^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ ⟨i,a⟩)
  have e : z i ^2 ≠ 1 := by
    intro k
    apply g
    dsimp only [v]
    rw [hz,← Int.cast_pow,k,Int.cast_one,sub_self]
  refine ⟨i,a,b,?_⟩
  have l : -1 ≤ z i := by by_contra! q; nlinarith
  have u : z i ≤ 1 := by by_contra! q; nlinarith
  by_contra ne
  rcases (show z i = -1 ∨ z i = 1 by omega) with h|h <;> simp [h] at e

include S in
theorem select {χ : R} {f : ℕ} (h : dualCodegree χ = f) (g : ℕ) (ne : χ ≠ d)
    (z : I → ℤ) (hz : ∀ i : I, χ (of i.rep) = z i) :
    ∃ i : I, i ≠ o ∧ δ i = i ∧ Selected f g (z i) := by
  by_cases special : f = 4 ∧ g = 6
  · obtain ⟨i,hi,eq,w⟩ := S.self_dual_zero (by rw [h,special.1]; norm_num) z hz
    exact ⟨i,hi,eq,iff_of_true w special⟩
  · obtain ⟨i,hi,eq,w⟩ := self_dual_support ne (fun i => by rw [hz,map_intCast])
    exact ⟨i,hi,eq,iff_of_false (fun e => w (by rw [hz,e,Int.cast_zero])) special⟩

end Frame

end CatLib.RankFive.Quadratic
