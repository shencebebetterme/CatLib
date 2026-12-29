/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:03:54 +08:00
-/
module

public import CatLib.Classification.Modular.GaloisSign
public import CatLib.Models.Ising.DataClassification

/-! # The two Ising orbits

The dimension of the spin line need not be fixed by a field automorphism.
The spin indicator, computed using the actual dimension and twist, is fixed.
It separates the two ribbons on every braided category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionCenter FusionTable RibbonRealization RibbonStructure
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The sum of the square of a spin twist and its inverse square
is a square root of two. -/
theorem spin_cosine_sq {z : ℂ} (hz : z ^ 8 = -1) :
    (z ^ 2 + z⁻¹ ^ 2) ^ 2 = 2 := by
  have ne : z ≠ 0 := (Charge.primitive ⟨z,hz⟩).ne_zero (by decide)
  field_simp
  linear_combination hz

namespace Marking
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D] (Q : Marking C) (R : Marking D)
    (r : RibbonStructure C) (s : RibbonStructure D)

def spinIndicator : ℂ :=
  let z := twistScalar ℂ r (Q.labels 2)
  ribbonSimpleDimensionOver ℂ r (Q.labels 2) / 2 * (z ^ 2 + z⁻¹ ^ 2)

theorem spin_dimension_sq : ribbonSimpleDimensionOver ℂ r (Q.labels 2) ^ 2 = 2 := by
  obtain ⟨b,rfl⟩ := Q.ribbons.surjective r
  rw [Q.ribbons_dimension,dimension_spin,mul_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  cases b <;> norm_num [spinSign]

theorem spinIndicator_sq : Q.spinIndicator r ^ 2 = 1 := by
  unfold spinIndicator
  rw [mul_pow,div_pow,Q.spin_dimension_sq,spin_cosine_sq (Q.spin_twist_eighth r)]
  norm_num

theorem ribbon_iff_indicator :
    EquivalentOver ℂ r s ↔ twistScalar ℂ r (Q.labels 2) = twistScalar ℂ s (R.labels 2) ∧
      Q.spinIndicator r = R.spinIndicator s := by
  rw [Q.ribbon_iff_spin R, and_comm]
  apply and_congr_right
  intro e
  have h := R.spin_twist_eighth s
  have ne : twistScalar ℂ s (R.labels 2) ^ 2 + (twistScalar ℂ s (R.labels 2))⁻¹ ^ 2 ≠ 0 :=
    fun a => by
      have v := spin_cosine_sq h
      rw [a] at v
      norm_num at v
  simp only [spinIndicator,e,mul_left_inj' ne,div_left_inj' (two_ne_zero (α := ℂ))]

theorem ribbons_indicator (b : Bool) :
    Q.spinIndicator (Q.ribbons b) = (spinSign b 2 : ℂ) *
      (dimension 2 / 2 * ((Q.charge : ℂ) ^ 2 + (Q.charge : ℂ)⁻¹ ^ 2)) := by
  simp only [spinIndicator,Q.ribbons_twist,Q.ribbons_dimension]
  change (spinSign b 2 : ℂ) * dimension 2 / 2 *
    (((spinSign b 2 : ℂ) * Q.charge.val) ^ 2 + ((spinSign b 2 : ℂ) * Q.charge.val)⁻¹ ^ 2) = _
  cases b <;> simp [spinSign]
  ring

theorem ribbon_iff_braided_indicator :
    EquivalentOver ℂ r s ↔ Nonempty (LinearBraidedEquivalence ℂ C D) ∧
      Q.spinIndicator r = R.spinIndicator s := by
  obtain ⟨b,rfl⟩ := Q.ribbons.surjective r
  obtain ⟨c,rfl⟩ := R.ribbons.surjective s
  rw [Q.ribbon_iff_parameter R, Q.braided_iff_charge R, ribbonParameter, ribbonParameter,
    Prod.mk.injEq,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  apply and_congr_right
  intro e
  have ne := Q.spinIndicator_sq (Q.ribbons false)
  rw [Q.ribbons_indicator,show (spinSign false 2 : ℂ) = 1 by rfl,one_mul] at ne
  rw [Q.ribbons_indicator,R.ribbons_indicator,← e]
  have nz : dimension 2 / 2 * ((Q.charge : ℂ) ^ 2 + (Q.charge : ℂ)⁻¹ ^ 2) ≠ 0 := by
    intro eq
    rw [eq] at ne
    norm_num at ne
  rw [mul_left_inj' nz]
  cases b <;> cases c <;> norm_num [spinSign]

end Marking

abbrev ModularModel := Modular.{1,0} (RankThree.table_laws .ising)

def spinIndicator (P : ModularModel) : ℂ :=
  letI := BraidedFusionCategory.ofExisting ℂ P.val.C
  Marking.spinIndicator P.val.identification P.val.ribbon

theorem spinIndicator_sq (P : ModularModel) : spinIndicator P ^ 2 = 1 := by
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  exact Marking.spinIndicator_sq P.val.identification P.val.ribbon

theorem spinIndicator_conjugate (P : ModularModel) (σ : ℂ ≃+* ℂ) :
    spinIndicator (P.conjugate σ) = spinIndicator P := by
  refine Eq.trans ?_ (map_sq_one σ (spinIndicator_sq P))
  change ribbonSimpleDimensionOver ℂ (P.val.conjugate σ).ribbon
    ((P.val.conjugate σ).labels 1) / 2 *
    (twistScalar ℂ (P.val.conjugate σ).ribbon ((P.val.conjugate σ).labels 1) ^ 2 +
      (twistScalar ℂ (P.val.conjugate σ).ribbon ((P.val.conjugate σ).labels 1))⁻¹ ^ 2) = _
  rw [P.val.conjugate_dimension,P.val.conjugate_twistScalar]
  simp only [spinIndicator,Marking.spinIndicator,map_mul,map_div₀,map_ofNat,map_add,
    map_inv₀,map_pow]
  rfl

theorem orbit_iff_indicator (P Q : ModularModel) :
    (∃ σ, P.val.ribbon.EquivalentOver ℂ (Q.conjugate σ).val.ribbon) ↔
      spinIndicator P = spinIndicator Q := by
  apply orbit_iff_of_primitive (n := 16) (fun X : ModularModel =>
    twistScalar ℂ X.val.ribbon (X.val.labels 1)) spinIndicator _ _ spinIndicator_conjugate
  · intro X Y
    let := BraidedFusionCategory.ofExisting ℂ X.val.C
    let := BraidedFusionCategory.ofExisting ℂ Y.val.C
    exact Marking.ribbon_iff_indicator X.val.identification Y.val.identification
      X.val.ribbon Y.val.ribbon
  · intro X
    let := BraidedFusionCategory.ofExisting ℂ X.val.C
    exact Charge.primitive ⟨_,Marking.spin_twist_eighth X.val.identification X.val.ribbon⟩
  · intro X σ
    exact X.val.conjugate_twistScalar σ 1

end CatLib.Ising

namespace CatLib.LowRankModular
open CategoryTheory PrimeModularRule

theorem ising_orbits : EntryOrbits (entry .ising) {8} {8,8} := by
  refine EntryOrbits.of_sign (entryCounts_prime .ising) (by decide)
    Ising.spinIndicator Ising.spinIndicator_sq ?_ Ising.orbit_iff_indicator
  intro P Q
  let := BraidedFusionCategory.ofExisting ℂ P.val.C
  let := BraidedFusionCategory.ofExisting ℂ Q.val.C
  exact Ising.Marking.ribbon_iff_braided_indicator P.val.identification Q.val.identification
    P.val.ribbon Q.val.ribbon

end CatLib.LowRankModular
