/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:26:29 +08:00
-/
module

public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts
public import CatLib.FusionCategory.Dimension.ExponentPrimes
public import CatLib.FusionCategory.Grading.DimensionFour
public import CatLib.FusionCategory.Indicators.Exponent
public import CatLib.FusionCategory.Indicators.SecondIndicator
public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.Modular.CentralCharge
public import CatLib.Modular.MugerCriterion
public import CatLib.Modular.PositiveInvertible
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # A modular category of dimension four and charge one is Witt trivial

A positive ribbon of charge one has Gauss sum two. In rank three this
would force the twist to square to the identity, making every simple
invertible by the second indicator formula. In rank four one of the
nonunit simples has trivial twist. It generates a group of order two
or four, hence contains an order-two boson, giving a Lagrangian algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory FusionCenter Limits
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Four unit vectors summing to zero split into opposite pairs. -/
private theorem one_of_three {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (h : a + b + c = 1) : a = 1 ∨ b = 1 ∨ c = 1 := by
  have na : a ≠ 0 := by intro e; simp [e] at ha
  have nb : b ≠ 0 := by intro e; simp [e] at hb
  have nc : c ≠ 0 := by intro e; simp [e] at hc
  have eq := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_one, ← Complex.inv_eq_conj ha, ← Complex.inv_eq_conj hb,
    ← Complex.inv_eq_conj hc] at eq
  field_simp at eq
  have z : (a - 1) * (b - 1) * (c - 1) = 0 := by linear_combination h - eq
  simpa [mul_eq_zero, sub_eq_zero, or_assoc] using z

private theorem signs_of_two {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : 2 * a + b = 1) : a ^ 2 = 1 ∧ b ^ 2 = 1 := by
  have e : a = 1 := by
    rcases one_of_three ha ha hb (by linear_combination h) with h' | h' | h'
    · exact h'
    · exact h'
    · have e : a = 0 := by linear_combination (h - h') / 2
      simp [e] at ha
  have f : b = -1 := by linear_combination h - 2 * e
  simp [e, f]

/-- A positive modular category whose twist squares to the identity
is pointed. The second indicators equal the positive dimensions. -/
theorem pointed_of_twist_square {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] {r : RibbonStructure C} (hr : PositiveRibbon r)
    (hm : r.IsModular ℂ) (ht : ∀ i, twistScalar ℂ r i ^ 2 = 1) :
    IsPointedTensorCategory (C := C) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let s := ribbonCenterOfSpherical ℂ p r.isSpherical
  have hu : CenterTwistInducedBy p s.toBraidingTwist := centerBraidingTwist_induced p
  have level : ribbonTwistLevel s = ribbonTwistLevel r :=
    braidedPairTwistLevel r p (fun _ => rfl) (hopfLinkCharacter_injective_of_isModular r hm)
      s hu r.isSpherical
  have period : ∀ i, twistScalar ℂ s i ^ 2 = 1 := by
    rw [← ribbonTwistLevel_dvd_iff, level, ribbonTwistLevel_dvd_iff]
    exact ht
  intro X hX
  let i := SimpleClass.of X
  let Z := centralInductionObj ℂ i.rep
  have periodic : ribbonTrace ℂ s Z ((End.of (s.θ.hom.app Z) ^ 2).asHom) =
      ribbonTrace ℂ s Z (𝟙 Z) := by
    rw [ribbonTrace_twist_pow]
    simpa [period] using (ribbonTrace_twist_pow ℂ s Z 0).symm
  rw [induction_twistSquare_trace p r.isSpherical s hu i.rep,
    centerDimension_eq_pivotalDimension p s hu] at periodic
  have ind : secondIndicator p i.rep = (fusionFPDim ℂ i.rep : ℂ) :=
    (mul_left_cancel₀ (sphericalGlobalDimension_ne_zero p r.isSpherical)
      (periodic.trans (pivotalDimension_inductionEnd ℂ p r.isSpherical i.rep))).trans (hr i)
  have pos := fusionFPDim_rep_pos ℂ i
  have e : fusionFPDim ℂ i.rep ^ 2 = 1 := by
    have cases := secondIndicator_simple p i.rep
    rw [ind] at cases
    rcases cases with h | h | h
    · exact False.elim ((Complex.ofReal_ne_zero.mpr pos.ne') h)
    all_goals apply Complex.ofReal_injective; simp [h]
  exact (tensorInvertible_of_fusionFPDim_sq ℂ i e).of_iso (SimpleClass.repOfIso X)

variable {X : Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}

private theorem gaussSum_two (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r = 1) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    (∑ i : SimpleClass X.C, twistScalar ℂ r i * (fusionFPDim ℂ i.rep : ℂ) ^ 2) = 2 := by
  rw [multiplicativeCentralCharge_eq r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)] at h
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass X.C))] at dim
  change (∑ i : SimpleClass X.C, fusionFPDim ℂ i.rep ^ 2) = 4 at dim
  unfold PositiveRibbon at hr
  have sq : Real.sqrt 4 = 2 := by norm_num
  simp only [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs, dim, sq, Complex.ofReal_ofNat] at h
  exact (div_eq_one_iff_eq (by norm_num : (2 : ℂ) ≠ 0)).mp h

private theorem pointed_and_boson (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r = 1) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    IsPointedTensorCategory (C := X.C) ∧
      ∃ i : SimpleClass X.C, i ≠ fusionUnitClass ℂ ∧ twistScalar ℂ r i = 1 := by
  let u := fusionUnitClass (C := X.C) ℂ
  let s := Finset.univ.erase u
  have du : fusionFPDim ℂ u.rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  have tu : twistScalar ℂ r u = 1 := twistScalar_vacuum r
  have gauss := gaussSum_two (X := X) hr h dim
  rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ u), tu, du,
    Complex.ofReal_one, one_pow, one_mul] at gauss
  have mass : (∑ i ∈ s, twistScalar ℂ r i * (fusionFPDim ℂ i.rep : ℂ) ^ 2) = 1 := by
    linear_combination gauss
  have pt : IsPointedTensorCategory (C := X.C) := by
    by_contra np
    have rank := FusionGrading.rank_of_four_nonpointed dim np
    obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp (show s.card = 2 by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, rank])
    have total := dim
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass X.C))] at total
    change (∑ i : SimpleClass X.C, fusionFPDim ℂ i.rep ^ 2) = 4 at total
    rw [← Finset.sum_erase_add (s := Finset.univ) _ (Finset.mem_univ u), du] at total
    change (∑ i ∈ s, fusionFPDim ℂ i.rep ^ 2) + 1 ^ 2 = 4 at total
    rw [hs] at total mass
    simp [hab] at total mass
    simp only [← Complex.ofReal_pow] at mass
    have weights (i : SimpleClass X.C) :
        fusionFPDim ℂ i.rep ^ 2 = 1 ∨ fusionFPDim ℂ i.rep ^ 2 = 2 := by
      simpa using FusionGrading.simple_sq_of_prime_square Nat.prime_two (C := X.C)
        (by norm_num; exact dim) i
    have signs : twistScalar ℂ r a ^ 2 = 1 ∧ twistScalar ℂ r b ^ 2 = 1 := by
      rcases weights a with ha | ha <;> rcases weights b with hb | hb
      · linarith
      · simp [ha, hb] at mass
        exact (signs_of_two (ribbonTwist_norm_one r b) (ribbonTwist_norm_one r a)
          (by linear_combination mass)).symm
      · simp [ha, hb] at mass
        exact signs_of_two (ribbonTwist_norm_one r a) (ribbonTwist_norm_one r b)
          (by linear_combination mass)
      · linarith
    apply np
    apply pointed_of_twist_square hr (r.isModular_iff_isMugerNondegenerate.mpr X.nd)
    intro i
    by_cases e : i = u
    · rw [e, tu, one_pow]
    have mem : i ∈ s := Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩
    rw [hs, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact signs.1
    · exact signs.2
  refine ⟨pt, ?_⟩
  have rank : Fintype.card (SimpleClass X.C) = 4 := by
    exact_mod_cast (((pointed_iff_globalFPDim_eq_rank ℂ).mp pt).symm.trans dim)
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp (show s.card = 3 by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, rank])
  have d (i : SimpleClass X.C) := fusionFPDim_rep_of_invertible ℂ i (pt _ inferInstance)
  simp [hs, hab, hac, hbc, d] at mass
  rcases one_of_three (ribbonTwist_norm_one r a) (ribbonTwist_norm_one r b)
      (ribbonTwist_norm_one r c) (by linear_combination mass) with e | e | e
  · exact ⟨a, Finset.ne_of_mem_erase (show a ∈ s by simp [hs]), e⟩
  · exact ⟨b, Finset.ne_of_mem_erase (show b ∈ s by simp [hs]), e⟩
  · exact ⟨c, Finset.ne_of_mem_erase (show c ∈ s by simp [hs]), e⟩

private theorem zero_of_boson (J : X.C) [Simple J] (hd : fusionFPDim ℂ J = 1)
    (hne : ¬ Nonempty (J ≅ 𝟙_ X.C)) (e : J ⊗ J ≅ 𝟙_ X.C)
    (c : (β_ J J).hom = 𝟙 _) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    classOf X = 0 := by
  let := BosonAlgebra.algebra e c
  refine zero_of_lagrangian X ((𝟙_ X.C) ⊞ J) ⟨BosonAlgebra.connectedEtale e c hne, ?_⟩
  have a : fusionFPDim ℂ ((𝟙_ X.C) ⊞ J) = fusionFPDim ℂ (𝟙_ X.C) + fusionFPDim ℂ J :=
    fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ X.C) J) biprod.total
  rw [a, fusionFPDim_unit, hd, dim]
  norm_num

/-- A dimension-four modular category with positive ribbon and central
charge one admits a Lagrangian algebra and is Witt trivial. -/
theorem class_zero_of_charge_one_of_four (hr : PositiveRibbon r)
    (h : multiplicativeCentralCharge r = 1) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4) :
    classOf X = 0 := by
  let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit ℂ
  obtain ⟨pt, i, hi, ht⟩ := pointed_and_boson (X := X) hr h dim
  have inv := pt i.rep inferInstance
  have hd := fusionFPDim_rep_of_invertible ℂ i inv
  have c := hr.self_braiding_eq_id i hd (by
    rw [← twistScalar_smul_id ℂ r i, ht, one_smul]
    rfl)
  have ne : ¬ Nonempty (i.rep ≅ 𝟙_ X.C) := fun e => hi (by
    simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr e)
  by_cases pair : Nonempty (i.rep ⊗ i.rep ≅ 𝟙_ X.C)
  · exact zero_of_boson (X := X) i.rep hd ne pair.some c dim
  let e := simpleClassEquivTensorUnits pt
  have card : Nat.card (Skeleton X.C)ˣ = 4 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    exact_mod_cast (((pointed_iff_globalFPDim_eq_rank ℂ).mp pt).symm.trans dim)
  have power := pow_card_eq_one' (x := e i)
  rw [card] at power
  have fourth : Nonempty ((i.rep ⊗ i.rep) ⊗ (i.rep ⊗ i.rep) ≅ 𝟙_ X.C) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    simp only [Skeleton.toSkeleton_tensorObj, ← Skeleton.one_eq]
    have hp := congrArg Units.val power
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hp
    simpa only [e, simpleClassEquivTensorUnits_val, pow_succ, pow_zero, one_mul, mul_assoc] using hp
  let : Simple (i.rep ⊗ i.rep) := (inv.tensor inv).simple
  apply zero_of_boson (X := X) (i.rep ⊗ i.rep) _ pair fourth.some _ dim
  · rw [fusionFPDim_tensor, hd, mul_one]
  · simp only [BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom, c]
    monoidal

end CatLib.Witt
