/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:44:48 +08:00
-/
module

public import CatLib.QuantumTopology.GaussSums
public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.Modular.ProjectiveCongruenceOver
public import Canon.Lemmas.TensorCat.DeligneGaussSum.Additional

/-! # Ribbon dimensions and twists in a Deligne product (R569)

Reindex the summation lemma for a general additive target. In particular,
multiplicativity works with every integer exponent, even when a sum
vanishes and without any characteristic-zero hypothesis.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe v
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [BraidedCategory C] [FusionCategory k D] [BraidedCategory D] [FusionCategory k E] [BraidedCategory E]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]
    {T : C × D ⥤ E} [T.Monoidal] (r : RibbonStructure C) (s : RibbonStructure D)
    (t : RibbonStructure E) (hp : TensorCat.IsDeligneProduct k T) (hb : TensorCat.IsProdBraided T)
    (ht : ∀ X Y, t.θ.hom.app (T.obj (X,Y)) = T.map (r.θ.hom.app X ×ₘ s.θ.hom.app Y))

private theorem zeroCount {A : Type*} [Fintype A] (f : A → ℕ) :
      (∑ a, f a) = 0 ↔ ∀ a, f a = 0 :=
    by simp only [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le (f a)),
      Finset.mem_univ, true_implies]

include hp hb ht

/-- A change of variables for arbitrary functions of two ribbon invariants. -/
theorem sumDeligne {M : Type*} [AddCommMonoid M] (f : k → k → M) :
    (∑ l : SimpleClass E, f (twistScalar k t l) (ribbonSimpleDimensionOver k t l)) =
      ∑ i : SimpleClass C, ∑ j : SimpleClass D,
        f (twistScalar k r i * twistScalar k s j)
          (ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k s j) := by
  let := BraidedFusionCategory.ofExisting k C
  let := BraidedFusionCategory.ofExisting k D
  let := BraidedFusionCategory.ofExisting k E
  let := isFusion k C
  let := isFusion k D
  let := Fintype.ofEquiv _ (labels C)
  let := Fintype.ofEquiv _ (labels D)
  let := Fintype.ofEquiv _ (labels E)
  have a := TensorCat.finsum_twistScalar_ribbonScalarDim_eq_sum_of_isDeligneProduct
    (θ := r.θ) (θ' := s.θ) (θE := t.θ) hp hb ht f
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp (labels E), ← Equiv.sum_comp (labels C)] at a
  simp_rw [← Equiv.sum_comp (labels D), twist, dimension] at a
  exact a

/-- All signed higher Gauss sums multiply. -/
theorem gaussDeligne (n : ℤ) :
    integerGaussSumOver k t n = integerGaussSumOver k r n * integerGaussSumOver k s n := by
  unfold integerGaussSumOver
  rw [sumDeligne r s t hp hb ht (fun u d => d ^ 2 * u ^ n), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_zpow, mul_mul_mul_comm]

/-- Both signs in the conventions of R569. -/
theorem gaussSignsDeligne :
    positiveGaussSum k t = positiveGaussSum k r * positiveGaussSum k s ∧
      negativeGaussSum k t = negativeGaussSum k r * negativeGaussSum k s := by
  constructor
  · simpa only [integerGaussSumOver_one] using gaussDeligne r s t hp hb ht 1
  · simpa only [integerGaussSumOver_neg_one] using gaussDeligne r s t hp hb ht (-1)

/-- The support of the joint distribution of twists and dimensions is
the componentwise product. Count exceptions to a proposed property. -/
theorem forallDeligne (P : k → k → Prop) :
    (∀ l : SimpleClass E, P (twistScalar k t l) (ribbonSimpleDimensionOver k t l)) ↔
      ∀ (i : SimpleClass C) (j : SimpleClass D),
        P (twistScalar k r i * twistScalar k s j)
          (ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k s j) := by
  have h := congrArg (fun a : ℕ => a = 0)
    (sumDeligne r s t hp hb ht (fun u d => if P u d then 0 else 1))
  simpa [zeroCount] using Iff.of_eq h

/-- The exact twist level of a Deligne product is the least common
multiple of the two levels. The vacuum in each factor detects the reverse
divisibility independently. -/
theorem levelDeligne :
    ribbonTwistLevelOver k t =
      Nat.lcm (ribbonTwistLevelOver k r) (ribbonTwistLevelOver k s) := by
  suffices H : ∀ n : ℕ, ribbonTwistLevelOver k t ∣ n ↔
      Nat.lcm (ribbonTwistLevelOver k r) (ribbonTwistLevelOver k s) ∣ n from
    Nat.dvd_antisymm ((H _).mpr dvd_rfl) ((H _).mp dvd_rfl)
  intro n
  rw [Nat.lcm_dvd_iff, ribbonTwistLevelOver_dvd_iff, ribbonTwistLevelOver_dvd_iff,
    ribbonTwistLevelOver_dvd_iff, forallDeligne r s t hp hb ht (fun u _ => u ^ n = 1)]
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

end CatLib.QuantumTopology
