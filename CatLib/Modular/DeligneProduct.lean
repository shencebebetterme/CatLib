/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:44:48 +08:00
-/
module

public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.Modular.TwistPeriod
public import CatLib.TensorCategory.DeligneGaussSum.Properties

/-! # Ribbon dimensions and twists in a Deligne product (R569)

Reindex the summation lemma for a general additive target. In particular,
multiplicativity works with every integer exponent, even when a sum
vanishes and without any characteristic-zero hypothesis.
-/

public section
namespace CatLib.TensorCategory.IsDeligneProduct
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe v
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D]
    [FusionCategory k E] [BraidedCategory E]
    {T : C × D ⥤ E} (hp : TensorCategory.IsDeligneProduct k T)
    (r : RibbonStructure C) (s : RibbonStructure D) (t : RibbonStructure E)
    [T.Monoidal] (hb : TensorCategory.IsProdBraided T) (ht : TensorCategory.IsProdTwist T r.θ s.θ t.θ)

include hp hb ht

/-- Test any joint property of the two ribbon invariants on pairs of simples.
The correspondence is pointwise and needs no enumeration of the classes. -/
theorem forall_twist_dimension (P : k → k → Prop) :
    (∀ l : SimpleClass E, P (FusionCenter.twistScalar k t l) (ribbonSimpleDimensionOver k t l)) ↔
      ∀ (i : SimpleClass C) (j : SimpleClass D),
        P (FusionCenter.twistScalar k r i * FusionCenter.twistScalar k s j)
          (ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k s j) := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  rw [← hp.simpleEquiv.forall_congr_right, Prod.forall]
  simp only [← ribbonScalarDim_rep, FusionCenter.twistScalar,
    hp.twistScalar_simpleEquiv ht, hp.ribbonScalarDim_simpleEquiv hb ht]

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]

/-- A change of variables for arbitrary functions of two ribbon invariants. -/
theorem sum_twist_dimension {M : Type*} [AddCommMonoid M] (f : k → k → M) :
    (∑ l : SimpleClass E, f (FusionCenter.twistScalar k t l) (ribbonSimpleDimensionOver k t l)) =
      ∑ i : SimpleClass C, ∑ j : SimpleClass D,
        f (FusionCenter.twistScalar k r i * FusionCenter.twistScalar k s j)
          (ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k s j) := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  have a := finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct
    (θ := r.θ) (θ' := s.θ) (θE := t.θ) hp hb ht f
  rw [finsum_eq_sum_of_fintype] at a
  simp_rw [ribbonScalarDim_rep] at a
  exact a

/-- All signed higher Gauss sums multiply. -/
theorem integerGaussSumOver_eq_mul (n : ℤ) :
    integerGaussSumOver k t n = integerGaussSumOver k r n * integerGaussSumOver k s n := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  have h := hp.finsum_twistScalar_zpow_mul_sq hb ht n
  simp only [finsum_eq_sum_of_fintype, ribbonScalarDim_rep] at h
  simp_rw [mul_comm (_ ^ n) (_ ^ (2 : ℕ))] at h
  exact h

/-- Both signs in the conventions of R569. -/
theorem gaussSums_eq_mul :
    positiveGaussSum k t = positiveGaussSum k r * positiveGaussSum k s ∧
      negativeGaussSum k t = negativeGaussSum k r * negativeGaussSum k s := by
  constructor
  · simpa only [integerGaussSumOver_one] using hp.integerGaussSumOver_eq_mul r s t hb ht 1
  · simpa only [integerGaussSumOver_neg_one] using hp.integerGaussSumOver_eq_mul r s t hb ht (-1)

omit hb [T.Monoidal] in
/-- The exact twist level of a Deligne product is the least common
multiple of the two levels. The vacuum in each factor detects the reverse
divisibility independently. -/
theorem ribbonTwistLevelOver_eq_lcm :
    ribbonTwistLevelOver k t =
      Nat.lcm (ribbonTwistLevelOver k r) (ribbonTwistLevelOver k s) := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  suffices H : ∀ n : ℕ, ribbonTwistLevelOver k t ∣ n ↔
      Nat.lcm (ribbonTwistLevelOver k r) (ribbonTwistLevelOver k s) ∣ n from
    Nat.dvd_antisymm ((H _).mpr dvd_rfl) ((H _).mp dvd_rfl)
  intro n
  rw [Nat.lcm_dvd_iff, ribbonTwistLevelOver_dvd_iff, ribbonTwistLevelOver_dvd_iff,
    ribbonTwistLevelOver_dvd_iff, ← hp.simpleEquiv.forall_congr_right, Prod.forall]
  have tw (i : SimpleClass C) (j : SimpleClass D) :
      FusionCenter.twistScalar k t (hp.simpleEquiv (i,j)) = FusionCenter.twistScalar k r i * FusionCenter.twistScalar k s j :=
    hp.twistScalar_simpleEquiv ht i j
  simp only [tw]
  constructor
  · intro h
    constructor
    · intro i
      simpa only [twistScalar_vacuum_over, mul_one] using
        h i (fusionUnitClass (C := D) k)
    · intro j
      simpa only [twistScalar_vacuum_over, one_mul] using
        h (fusionUnitClass (C := C) k) j
  · rintro ⟨a,b⟩ i j
    rw [mul_pow, a, b, one_mul]

end CatLib.TensorCategory.IsDeligneProduct
