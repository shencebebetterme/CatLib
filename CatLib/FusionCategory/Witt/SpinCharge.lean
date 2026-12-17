/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:32:31 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FermionCharge
public import CatLib.FusionCategory.Witt.DimensionFour
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.NumberTheory.CyclotomicProjection
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Primitive charge in dimension four

The automorphism acting by ninth powers on sixteenth roots fixes every
twist of an invertible in dimension four and negates a primitive charge.
Hence the category is nonpointed. In the rank-three case, the two Gauss
sums force the two invertible twists to be opposite.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section Arithmetic
variable {z : ℂ} (hz : IsPrimitiveRoot z 16)

include hz in
private theorem phase_automorphism :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = -z ∧ ∀ a : ℂ, a ^ 8 = 1 → σ a = a := by
  obtain ⟨σ,hσ⟩ := CyclotomicProjection.power_automorphism (N := 16) (k := 9)
    (by decide) (by decide)
  refine ⟨σ, ?_, fun a ha => ?_⟩
  · have eq : (z ^ 8) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
    have neg := (sq_eq_one_iff.mp eq).resolve_left
      (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))
    rw [hσ _ hz.pow_eq_one, pow_succ, neg, neg_one_mul]
  · have eq : a ^ 16 = 1 := by rw [show 16 = 8 * 2 from rfl, pow_mul, ha, one_pow]
    rw [hσ _ eq, pow_succ, ha, one_mul]

include hz in
private theorem opposite_twists {a b : ℂ} (ha : a ^ 8 = 1) (hb : IsOfFinOrder b)
    (g : 1 + a + 2 * b = 2 * z) : a = -1 := by
  obtain ⟨σ,neg,fix⟩ := phase_automorphism hz
  have f := congrArg σ g
  rw [map_add, map_add, map_mul, map_mul, map_one, map_ofNat, fix a ha, neg] at f
  have e : 2 * z + (1 + a) = -(2 * σ b) := by linear_combination f
  have d : 2 * z - (1 + a) = 2 * b := by linear_combination -g
  obtain ⟨m,hm,order⟩ := isOfFinOrder_iff_pow_eq_one.mp hb
  have norm := Complex.norm_eq_one_of_pow_eq_one order hm.ne'
  have norm' := Complex.norm_eq_one_of_pow_eq_one
    (show (σ b)^m = 1 by rw [← map_pow, order, map_one]) hm.ne'
  have zn := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  have p := parallelogram_law_with_norm ℂ (2 * z) (1 + a)
  simp only [e, d, norm_neg, norm_mul, Complex.norm_ofNat, norm, norm', zn] at p
  have az : ‖1 + a‖ = 0 := by nlinarith
  linear_combination norm_eq_zero.mp az

end Arithmetic

section Invertible
open PointedBraiding
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}

/-- The twist of an invertible object of order dividing four has order
dividing eight, by multiplicativity of monodromy. -/
theorem twist_eighth_of_fourth (hr : PositiveRibbon r) (i : SimpleClass C)
    (inv : IsTensorInvertible i.rep) (four : toSkeleton i.rep ^ 4 = 1) :
    twistScalar ℂ r i ^ 8 = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let u := ((isTensorInvertible_iff_isUnit i.rep).mp inv).unit
  have h : u ^ 4 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact four
  let S := split_of_isAlgClosed C ℂ
  let m : (Skeleton C)ˣ →* ℂˣ := MonoidHom.mk' (fun v => monodromy S v u)
    (fun v w => monodromy_mul S v w u)
  have e := congrArg m h
  rw [map_pow, map_one] at e
  change monodromy S u u ^ 4 = 1 at e
  rw [monodromy_self, ← sq, ← pow_mul] at e
  have pair : Nonempty (i.rep ≅ PointedBraiding.rep u) :=
    toSkeleton_eq_toSkeleton_iff.mp (toSkeleton_fromSkeleton_obj u.val).symm
  let : Simple (i.rep ⊗ i.rep) := (inv.tensor inv).simple
  have eq : twistScalar ℂ r i = (self S u : ℂ) := smul_left_injective ℂ (id_nonzero _)
    ((hr.self_braiding_eq_twist i (fusionFPDim_rep_of_invertible ℂ i inv)).symm.trans
      (self_spec_of_iso S pair.some))
  rw [eq, ← Units.val_pow_eq_pow_val, show (self S u)^8 = 1 from e, Units.val_one]

end Invertible

section Primitive
variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C} {z : ℂ}

private theorem gauss_four (hr : PositiveRibbon r) (h : multiplicativeCentralCharge r = z)
    (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    (∑ i : SimpleClass X.C, twistScalar ℂ r i * ((fusionFPDim ℂ i.rep ^ 2 : ℝ) : ℂ)) =
      2 * z := by
  rw [multiplicativeCentralCharge_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)] at h
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass X.C))] at dim
  change (∑ i : SimpleClass X.C, fusionFPDim ℂ i.rep ^ 2) = 4 at dim
  unfold PositiveRibbon at hr
  have sq : Real.sqrt 4 = 2 := by norm_num
  simp only [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, dim, sq, Complex.ofReal_ofNat] at h
  simp only [Complex.ofReal_pow, mul_comm (2 : ℂ)]
  exact (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp h

/-- A primitive sixteenth root of unity as charge rules out the pointed case. -/
theorem nonpointed_of_primitive (hr : PositiveRibbon r) (h : multiplicativeCentralCharge r = z)
    (hz : IsPrimitiveRoot z 16) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    ¬ IsPointedTensorCategory (C := X.C) := by
  intro pt
  let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit ℂ
  have gauss := gauss_four (X := X) hr h dim
  have du (i : SimpleClass X.C) := fusionFPDim_rep_of_invertible ℂ i (pt _ inferInstance)
  simp only [du, one_pow, Complex.ofReal_one, mul_one] at gauss
  obtain ⟨σ,neg,fix⟩ := phase_automorphism hz
  have card : Nat.card (Skeleton X.C)ˣ = 4 := by
    rw [← Nat.card_congr (simpleClassEquivTensorUnits pt), Nat.card_eq_fintype_card]
    exact_mod_cast (((pointed_iff_globalFPDim_eq_rank ℂ).mp pt).symm.trans dim)
  have fixed (i : SimpleClass X.C) : σ (twistScalar ℂ r i) = twistScalar ℂ r i := by
    apply fix
    apply twist_eighth_of_fourth hr i (pt _ inferInstance)
    have power := pow_card_eq_one' (x := simpleClassEquivTensorUnits pt i)
    rw [card, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one] at power
    exact power
  have e := congrArg σ gauss
  simp only [map_sum, fixed, map_mul, map_ofNat, neg] at e
  exact hz.ne_zero (by decide) (by linear_combination (e - gauss) / 4)

private theorem simple_pair (dim : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := X.C)) :
    ∃ a b : SimpleClass X.C, a ≠ b ∧
      (Finset.univ.erase (fusionUnitClass ℂ)) = {a,b} ∧
      fusionFPDim ℂ a.rep ^ 2 = 1 ∧ fusionFPDim ℂ b.rep ^ 2 = 2 := by
  let u := fusionUnitClass (C := X.C) ℂ
  have rank := FusionGrading.rank_of_four_nonpointed dim np
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp (show (Finset.univ.erase u).card = 2 by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, rank])
  have du : fusionFPDim ℂ u.rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  have total := dim
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass X.C))] at total
  change (∑ i : SimpleClass X.C, fusionFPDim ℂ i.rep ^ 2) = 4 at total
  rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ u), du, hs] at total
  simp [hab] at total
  rcases FusionGrading.simple_sq_of_prime_square Nat.prime_two (C := X.C)
      (by norm_num; exact dim) a with ha | ha
  · exact ⟨a, b, hab, hs, ha, by linarith⟩
  · norm_num at ha
    exact ⟨b, a, hab.symm, hs.trans (Finset.pair_comm _ _), by linarith, ha⟩

private theorem invertible_square {a b : SimpleClass X.C}
    (hs : Finset.univ.erase (fusionUnitClass ℂ) = {a,b})
    (ha : fusionFPDim ℂ a.rep ^ 2 = 1) (hb : fusionFPDim ℂ b.rep ^ 2 = 2) :
    Nonempty (a.rep ⊗ a.rep ≅ 𝟙_ X.C) := by
  let : Simple (a.repᘁ : X.C) := simple_rightDual ℂ a.rep
  let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit ℂ
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ a ha
  let := (inv.pairing_isIso (a.repᘁ : X.C)).2
  let pair := (asIso (η_ a.rep (a.repᘁ : X.C))).symm
  let i := SimpleClass.of (a.repᘁ : X.C)
  let e : i.rep ≅ (a.repᘁ : X.C) := SimpleClass.repOfIso _
  have hi : fusionFPDim ℂ i.rep ^ 2 = 1 := by
    rw [fusionFPDim_iso ℂ e, fusionFPDim_dual_rep, ha]
  by_cases h : i = fusionUnitClass ℂ
  · let unit : i.rep ≅ 𝟙_ X.C := (eqToIso (congrArg SimpleClass.rep h)) ≪≫ fusionUnitClassRepIso ℂ
    let bad := (ρ_ a.rep).symm ≪≫ whiskerLeftIso a.rep (unit.symm ≪≫ e) ≪≫ pair
    have ne := Finset.ne_of_mem_erase (show a ∈ Finset.univ.erase (fusionUnitClass ℂ) by simp [hs])
    exact (ne ((SimpleClass.of_rep a).symm.trans (SimpleClass.of_eq_iff.mpr ⟨bad⟩))).elim
  have mem : i ∈ Finset.univ.erase (fusionUnitClass ℂ) :=
    Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
  rw [hs, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with h | h
  · exact ⟨whiskerLeftIso a.rep (eqToIso (congrArg SimpleClass.rep h.symm) ≪≫ e) ≪≫ pair⟩
  · rw [h, hb] at hi
    norm_num at hi

/-- A positive four-dimensional modular category with primitive
sixteenth-root charge contains an order-two fermion. -/
theorem fermionicFour_of_primitive (hr : PositiveRibbon r) (h : multiplicativeCentralCharge r = z)
    (hz : IsPrimitiveRoot z 16) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    FermionicFour X z := by
  refine FermionicFour.of_ribbon ?_ dim hr h
  have np := nonpointed_of_primitive (X := X) hr h hz dim
  obtain ⟨a,b,hab,hs,ha,hb⟩ := simple_pair (X := X) dim np
  have square := invertible_square (X := X) hs ha hb
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ a ha
  have order : toSkeleton a.rep ^ 4 = 1 := by
    have two := toSkeleton_eq_toSkeleton_iff.mpr square
    rw [Skeleton.toSkeleton_tensorObj, ← Skeleton.one_eq, ← sq] at two
    rw [show 4 = 2 * 2 from rfl, pow_mul, two, one_pow]
  have hd := fusionFPDim_rep_of_invertible ℂ a inv
  let u := fusionUnitClass (C := X.C) ℂ
  have du : fusionFPDim ℂ u.rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  have tu : twistScalar ℂ r u = 1 := twistScalar_vacuum r
  have gauss := gauss_four (X := X) hr h dim
  rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ u), tu, du] at gauss
  change Finset.univ.erase u = {a,b} at hs
  rw [hs, Finset.sum_insert (by simpa using hab : a ∉ ({b} : Finset (SimpleClass X.C))),
    Finset.sum_singleton, ha, hb] at gauss
  simp only [one_pow, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one] at gauss
  have neg := opposite_twists hz (twist_eighth_of_fourth hr a inv order)
    (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    (by linear_combination gauss)
  refine ⟨a.rep, square, ?_⟩
  rw [hr.self_braiding_eq_twist a hd, neg, neg_one_smul]

/-- In dimension four, equal primitive sixteenth-root central charges
imply Witt equivalence for positive modular categories. -/
theorem class_eq_of_charge_order_16 {Y : Model ℂ} [Fintype (SimpleClass Y.C)]
    {s : RibbonStructure Y.C} (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (h : multiplicativeCentralCharge r = multiplicativeCentralCharge s)
    (hz : IsPrimitiveRoot (multiplicativeCentralCharge s) 16)
    (dx : fusionGlobalFPDim (C := X.C) ℂ = 4) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    classOf X = classOf Y :=
  (fermionicFour_of_primitive (X := X) hr h hz dx).class_eq
    (fermionicFour_of_primitive (X := Y) hs rfl hz dy)

end Primitive
end CatLib.Witt
