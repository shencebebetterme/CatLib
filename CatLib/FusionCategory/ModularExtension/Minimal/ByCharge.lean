/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:25:46 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.ChargeInvariant
public import CatLib.FusionCategory.ModularHeight.IsingPairProduct
public import CatLib.FusionCategory.Pointed.Braided.PrescribedDegrees
public import CatLib.Models.GradedVec.Scalar.SuperModels
public import CatLib.TensorCategory.SimpleGroup.Properties

/-!
# The sixteen-fold way by positive central charge

Write the central charge as the phase of a half-integer `n / 2`. Odd indices
give the Ising fusion rules. Among even indices, the residue modulo four
selects the Klein group or the cyclic group and the embedding of the fermion.

The statement follows quantum-topology 4934c65, R0491, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory Limits FusionCenter Sixteen
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace HalfCharges

/-- The phase of a half-integer, for any choice of integral lift. -/
theorem phase_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) = Ising.ζ ^ n := by
  rw [Ising.ζ, ← Complex.exp_int_mul]
  congr 1
  ring

theorem phase_eq_iff (m n : ℤ) :
    Ising.ζ ^ m = Ising.ζ ^ n ↔ (16 : ℤ) ∣ m - n := by
  rw [← div_eq_one_iff_eq (zpow_ne_zero n (Ising.ζ_primitive.ne_zero (by decide))),
    ← zpow_sub₀ (Ising.ζ_primitive.ne_zero (by decide)), Ising.ζ_primitive.zpow_eq_one_iff_dvd]
  norm_num

theorem phase_pow_eight (n : ℤ) : (Ising.ζ ^ n) ^ 8 = 1 ↔ Even n := by
  rw [← zpow_natCast, ← zpow_mul, Ising.ζ_primitive.zpow_eq_one_iff_dvd, even_iff_two_dvd]
  norm_num
  omega

theorem phase_pow_four (n : ℤ) : (Ising.ζ ^ n) ^ 4 = 1 ↔ (4 : ℤ) ∣ n := by
  rw [← zpow_natCast, ← zpow_mul, Ising.ζ_primitive.zpow_eq_one_iff_dvd]
  norm_num
  omega

end HalfCharges

namespace VecG

/-- Klein-four sign models. With parameter zero the sign exponent is
`a b′` (toric code), and with parameter one it is `a a′ + b b′ + a b′`
(three fermions). The marked fermion has degree `(1,1)` in either basis. -/
def kleinSign (d : ZMod 2) :=
  signCocycle ℂ (fun x y : ZMod 2 × ZMod 2 => d * (x.1 * y.1 + x.2 * y.2) + x.1 * y.2)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add]; ring)

/-- The degree with fermionic self-braiding distinguished by the embedding. -/
def diagonal : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1,1)

theorem kleinSign_diag (d : ZMod 2) (g : Multiplicative (ZMod 2 × ZMod 2)) :
    ((kleinSign d).val.2 g g : ℂ) =
      if g = 1 then 1 else if g = diagonal then -1 else (zsign ℂ d : ℂ) := by
  have e : ∀ (d : ZMod 2) (g : Multiplicative (ZMod 2 × ZMod 2)),
      d * (g.toAdd.1 * g.toAdd.1 + g.toAdd.2 * g.toAdd.2) + g.toAdd.1 * g.toAdd.2 =
        if g = 1 then 0 else if g = diagonal then 1 else d := by decide
  change (zsign ℂ (d * (g.toAdd.1 * g.toAdd.1 + g.toAdd.2 * g.toAdd.2) +
    g.toAdd.1 * g.toAdd.2) : ℂ) = _
  rw [e]
  split_ifs <;> simp [zsign_zero, zsign_one]

/-- Change from the generators `(fermion, odd line)` to diagonal marking. -/
def diagonalBasis : Multiplicative (ZMod 2 × ZMod 2) ≃* Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := Multiplicative.ofAdd (g.toAdd.1, g.toAdd.1 + g.toAdd.2)
  invFun g := Multiplicative.ofAdd (g.toAdd.1, g.toAdd.1 + g.toAdd.2)
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
  map_mul' := by decide

end VecG

namespace IsMinimalExtension
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}
  {ι : SVec ℂ ⥤ C} [ι.Braided] (h : IsMinimalExtension ι)
local notation "ψ" => ι.obj (SVec.oddLine ℂ)

include h

theorem fermion_dimension_twist (hr : PositiveRibbon r) :
    FusionCenter.ribbonTrace ℂ r ψ (𝟙 _) = 1 ∧ r.θ.hom.app ψ = (-1 : ℂ) • 𝟙 ψ :=
  ⟨hr.invertible_dim h.fermion.invertible, ModularHeight.fermion_twist hr h.fermion⟩

variable [Fintype (SimpleClass C)]

theorem exists_charge_index (hr : PositiveRibbon r) :
    ∃ n : ℤ, multiplicativeCentralCharge r =
      Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) := by
  obtain ⟨A,e⟩ := h.exists_modularExtension_sVec
  let i := Mext.index (Additive.ofMul A.cls)
  refine ⟨i.val, ?_⟩
  rw [← Mext.chargePhase_of_over A e hr, HalfCharges.phase_int, zpow_natCast]
  exact HalfCharges.phase i

/-- The nonintegral charges give the rank-three Ising presentation,
including the distinguished spin object and both of its fusion rules. -/
theorem ising_of_odd (hr : PositiveRibbon r) {n : ℤ}
    (e : multiplicativeCentralCharge r = Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8))
    (odd : Odd n) :
    IsIsingType (multiplicativeCentralCharge r) ι ∧ Nat.card (SimpleClass C) = 3 ∧
      ∃ σ : C, Simple σ ∧
        (∀ Y : C, Simple Y →
          Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ)) ∧
        Nonempty (ψ ⊗ σ ≅ σ) ∧
        (∃ b : BinaryBicone (𝟙_ C) ψ, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) ∧
        FusionCenter.ribbonTrace ℂ r σ (𝟙 _) = (Real.sqrt 2 : ℂ) ∧
        r.θ.hom.app σ = multiplicativeCentralCharge r • 𝟙 σ := by
  have := h.isFusion
  have := h.simple_fermion
  have := FusionCategory.simpleUnit (C := C) ℂ
  have inv := h.isInvariant_charge hr
  rcases h.exists_ising_or_pointed with
    ⟨σ, hσ, ho, hu, hf, hall, ht, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a, ha, ho, hu, hf, hfa, hall, hinv⟩
  · have sq : ∃ b : BinaryBicone (𝟙_ C) ψ, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt) :=
      ⟨b, ⟨hb⟩, ⟨t⟩⟩
    refine ⟨(h.isIsingType_of_isInvariant inv hσ ho hu hf hall ht sq).2, ?_,
      σ, hσ, hall, ht, sq, h.spin_dim hr b hb t, h.twist_off_lines hr hu hf⟩
    let X : Fin 3 → C := ![𝟙_ C, ψ, σ]
    suffices Nonempty (Fin 3 ≃ SimpleClass C) by
      rw [← Nat.card_congr this.some, Nat.card_fin]
    refine ⟨SimpleClass.equivOfRepresentatives X ?_ ?_ ?_⟩
    · intro i
      fin_cases i <;> simp [X] <;> infer_instance
    · rintro i j ⟨f⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exfalso
      · exact h.isEmpty_fermion_iso_unit.false f.symm
      · exact hu.false f.symm
      · exact h.isEmpty_fermion_iso_unit.false f
      · exact hf.false f.symm
      · exact hu.false f
      · exact hf.false f
    · intro Y hY
      rcases hall Y hY with hy|hy|hy
      · exact ⟨0,hy⟩
      · exact ⟨1,hy⟩
      · exact ⟨2,hy⟩
  · exfalso
    apply (Int.not_even_iff_odd.mpr odd)
    rw [← HalfCharges.phase_pow_eight, ← HalfCharges.phase_int, ← e,
      show 8 = 4 * 2 by decide, pow_mul]
    rcases h.isCyclicType_or_isKleinType_of_isInvariant inv ha ho hu hf hfa hall hinv with
      ⟨h4,_⟩|⟨h4,_⟩ <;> rw [h4] <;> norm_num

omit h [Fintype (SimpleClass C)] in
private theorem card_of_group {G : Type*} [Group G] {x : G → C} (hx : IsGroupOfSimples x) :
    Nat.card (SimpleClass C) = Nat.card G :=
  Nat.card_congr (SimpleClass.equivOfRepresentatives x hx.simple
    (fun _ _ ⟨e⟩ => hx.eq_of_iso e) hx.exists_iso).symm

/-- Integral charges give pointed categories. The parity of the charge
determines the fusion group and its marked element of order two. -/
theorem pointed_of_even (hr : PositiveRibbon r) {n : ℤ}
    (e : multiplicativeCentralCharge r = Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8))
    (even : Even n) :
    IsPointedTensorCategory (C := C) ∧ Nat.card (SimpleClass C) = 4 ∧
      ((4 : ℤ) ∣ n → IsKleinType (multiplicativeCentralCharge r) ι ∧
        ∃ x : Multiplicative (ZMod 2 × ZMod 2) → C, IsGroupOfSimples x ∧
          orderOf VecG.diagonal = 2 ∧ Nonempty (x VecG.diagonal ≅ ψ)) ∧
      (¬ (4 : ℤ) ∣ n → IsCyclicType (multiplicativeCentralCharge r) ι ∧
        ∃ x : Multiplicative (ZMod 4) → C, IsGroupOfSimples x ∧
          ∃ g, orderOf g = 2 ∧ Nonempty (x g ≅ ψ) ∧ ∀ y, orderOf y = 2 → y = g) ∧
      ∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) → IsEmpty (X ≅ ψ) →
        FusionCenter.ribbonTrace ℂ r X (𝟙 _) = 1 ∧
        r.θ.hom.app X = multiplicativeCentralCharge r • 𝟙 X := by
  have := h.isFusion
  have := h.simple_fermion
  have := h.additive
  have inv := h.isInvariant_charge hr
  have eq4 : multiplicativeCentralCharge r ^ 4 = 1 ↔ (4 : ℤ) ∣ n := by
    rw [e, HalfCharges.phase_int, HalfCharges.phase_pow_four]
  have dims (hp : IsPointedTensorCategory (C := C)) (X : C) (hX : Simple X)
      (hu : IsEmpty (X ≅ 𝟙_ C)) (hf : IsEmpty (X ≅ ψ)) :=
    And.intro (hr.invertible_dim (hp X hX)) (h.twist_off_lines hr hu hf)
  rcases h.exists_ising_or_pointed with
    ⟨σ, hσ, ho, hu, hf, hall, ht, sq⟩ | ⟨a, ha, ho, hu, hf, hfa, hall, hinv⟩
  · have k := (h.isIsingType_of_isInvariant inv hσ ho hu hf hall ht sq).1
    rw [e, HalfCharges.phase_int, (HalfCharges.phase_pow_eight n).mpr even] at k
    norm_num at k
  obtain ⟨t⟩ := nonempty_map_fermion_tensor_iso_unit ι
  have β := h.braiding_self_eq_smul_of_isInvariant inv ho hinv
  rcases h.nonempty_tensor_self_iso_of_isOdd ho hinv with ⟨⟨eaa⟩⟩ | ⟨⟨eaa⟩⟩
  · obtain ⟨p, hp⟩ := h.isKleinType_of_tensor_self_iso_unit ha ho hu hf hall eaa β
    obtain ⟨hx, hψ⟩ := isGroupOfSimples_klein t h.isEmpty_fermion_iso_unit hu hf hfa hall eaa
    refine ⟨hx.isPointed, ?_, fun _ =>
      ⟨hp, _, hx.comp_mulEquiv VecG.diagonalBasis, ?_, hψ⟩,
      fun h4 => (h4 (eq4.mp p)).elim, dims hx.isPointed⟩
    · rw [card_of_group hx, Nat.card_eq_fintype_card]
      decide
    · exact orderOf_eq_prime (by decide) (by decide)
  · obtain ⟨p,hp⟩ := h.isCyclicType_of_tensor_self_iso_fermion ha hu hf hfa hall eaa β
    obtain ⟨hx, hψ⟩ := isGroupOfSimples_zmod_four t h.isEmpty_fermion_iso_unit hu hf hfa hall eaa
    refine ⟨hx.isPointed, ?_, ?_, fun _ => ⟨hp, _, hx, Multiplicative.ofAdd 2, ?_, hψ, ?_⟩,
      dims hx.isPointed⟩
    · rw [card_of_group hx, Nat.card_eq_fintype_card]
      decide
    · intro h4
      rw [eq4.mpr h4] at p
      norm_num at p
    · exact orderOf_eq_prime (by decide) (by decide)
    · intro y hy
      exact (by decide : ∀ x : Multiplicative (ZMod 4), x ^ 2 = 1 ∧ x ≠ 1 →
        x = Multiplicative.ofAdd 2) y (orderOf_eq_prime_iff.mp hy)

/-- The Klein cases with real charge are the toric code (`d = 0`) and
three-fermion (`d = 1`) graded categories. The linear braided equivalence
sends the distinguished fermion to the line in degree `(1,1)`. -/
theorem equiv_kleinSign (hr : PositiveRibbon r) (d : ZMod 2)
    (e : multiplicativeCentralCharge r = (VecG.zsign ℂ d : ℂ)) :
    ∃ E : LinearBraidedEquivalence ℂ C (VecG ℂ (AbelianThreeCocycle.associator (VecG.kleinSign d))),
      Nonempty (E.equiv.functor.obj ψ ≅
        VecG.single ℂ (AbelianThreeCocycle.associator (VecG.kleinSign d)) VecG.diagonal) := by
  have := h.additive
  obtain ⟨n, hn⟩ := h.exists_charge_index hr
  have h4 : (4 : ℤ) ∣ n := by
    rw [← HalfCharges.phase_pow_four, ← HalfCharges.phase_int, ← hn, e]
    unfold VecG.zsign
    split <;> norm_num
  have even : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4)
  obtain ⟨pt, _, klein, _, _⟩ := h.pointed_of_even hr hn even
  obtain ⟨_, x, hx, _, ⟨f⟩⟩ := klein h4
  have := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨u⟩ := hx.unit_iso inferInstance
  have diag : ∀ g, (β_ (x g) (x g)).hom =
      ((VecG.kleinSign d).val.2 g g : ℂ) • 𝟙 _ := by
    intro g
    rw [VecG.kleinSign_diag]
    split_ifs with h1 h2
    · subst g
      apply braiding_self_eq_smul_of_iso u.symm
      rw [one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    · subst g
      apply braiding_self_eq_smul_of_iso f.symm
      rw [braiding_map_fermion ι, neg_smul, one_smul]
    · let := hx.simple g
      let i := SimpleClass.of (x g)
      let a : i.rep ≅ x g := SimpleClass.repOfIso _
      have hi := (pt (x g) (hx.simple g)).of_iso a.symm
      have t := h.twist_off_lines hr
        (show IsEmpty (x g ≅ 𝟙_ C) from ⟨fun j => h1 (hx.eq_of_iso (j ≪≫ u.symm))⟩)
        (show IsEmpty (x g ≅ ψ) from ⟨fun j => h2 (hx.eq_of_iso (j ≪≫ f.symm))⟩)
      have q := hr.self_braiding_eq_twist i (fusionFPDim_rep_of_invertible ℂ i hi)
      rw [twistScalar_of_iso r i a t, e] at q
      exact braiding_self_eq_smul_of_iso a q
  obtain ⟨E, labels⟩ := PointedBraiding.exists_equivalence_delta (VecG.kleinSign d) x hx diag
  exact ⟨E, ⟨E.equiv.functor.mapIso f.symm ≪≫ (labels VecG.diagonal).some⟩⟩

/-- Indices congruent to zero modulo sixteen give the toric code. -/
theorem toricCode (hr : PositiveRibbon r) {n : ℤ}
    (e : multiplicativeCentralCharge r = Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8))
    (hn : (16 : ℤ) ∣ n) :
    Nonempty (LinearBraidedEquivalence ℂ C
      (VecG ℂ (AbelianThreeCocycle.associator (VecG.kleinSign 0)))) := by
  refine ⟨(h.equiv_kleinSign hr 0 ?_).choose⟩
  rw [e, HalfCharges.phase_int, VecG.zsign_zero, Units.val_one,
    Ising.ζ_primitive.zpow_eq_one_iff_dvd]
  exact_mod_cast hn

/-- Indices congruent to eight modulo sixteen give the three-fermion category. -/
theorem threeFermion (hr : PositiveRibbon r) {n : ℤ}
    (e : multiplicativeCentralCharge r = Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8))
    (hn : (16 : ℤ) ∣ n - 8) :
    Nonempty (LinearBraidedEquivalence ℂ C
      (VecG ℂ (AbelianThreeCocycle.associator (VecG.kleinSign 1)))) := by
  refine ⟨(h.equiv_kleinSign hr 1 ?_).choose⟩
  rw [e, HalfCharges.phase_int, (HalfCharges.phase_eq_iff n 8).mpr hn, VecG.zsign_one]
  simpa using Ising.ζ_pow_eight

end IsMinimalExtension
end CatLib.TensorCategory
