/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:04:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallDimension
public import CatLib.HopfAlgebra.Quantum.SmallDimensionVerma
import CatLib.HopfAlgebra.Quantum.SmallCommutator
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # The exact toral dimension of the reduced small quantum group

The specialized Verma coefficients descend through the period ideal. Evaluating
at the fundamental weights separates toral monomials, without imposing any
coprimality condition on the Cartan determinant. The grouplike property turns
this separation into linear independence.
-/

public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Coalgebra HopfAlgebra Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {k ι : Type*} [Field k] (D : Datum k ι) {n : ℕ}
    (hp : ∀ i, IsPrimitiveRoot (D.param i) n)
local notation "S" => Specialized D

include hp in
theorem torus_period_central (i : ι) (u : S) :
    Commute (specialize D (torus D i) ^ n) u := by
  induction u using generator_induction D with
  | one => exact Commute.one_right _
  | smul c _ h => exact h.smul_right c
  | add _ _ h g => exact h.add_right g
  | gen s j b _ h =>
    refine Commute.mul_right ?_ h
    have aux (r : ℕ) :
        specialize D (torus D i) ^ r * dp D s j b =
          weight (D.param i) (r * displacement D s j b i) •
            (dp D s j b * specialize D (torus D i) ^ r) := by
      induction r with
      | zero => simp
      | succ r hr =>
        rw [pow_succ, mul_assoc, torus_dp, mul_smul_comm, ← mul_assoc, hr, smul_mul_assoc,
          smul_smul, ← weight_add, Nat.cast_succ, add_mul, one_mul, add_comm _ (_ * _), mul_assoc]
    rw [Commute, SemiconjBy, aux, period_weight D hp, one_smul]
  | tor j _ h =>
    refine Commute.mul_right (Commute.pow_left ?_ n) h
    exact (generator_relations D).torus i j
  | inv j _ h =>
    refine Commute.mul_right (Commute.pow_left ?_ n) h
    have e := (show Commute (Kinv D j) (K D i) from Kinv_mul_K_other D j i).symm.map
      (fromOrdinary D)
    rw [K, Kinv, fromOrdinary_gen, fromOrdinary_gen] at e
    exact e

variable [CharZero k]

include hp in
/-- Right torus eigenfunctionals of integral weight descend through the period. -/
theorem vermaCoefficient_descends (x : ι → ℤ) (g : S →ₗ[k] k)
    (gt : ∀ (u : S) (i : ι),
      g (u * specialize D (torus D i)) = weight (D.param i) (x i) * g u) :
    ∃ f : Reduced D n →ₗ[k] k, ∀ a, f (reduce D n a) = g a := by
  have gp (u : S) (i : ι) (r : ℕ) :
      g (u * specialize D (torus D i) ^ r) = weight (D.param i) (r*x i) * g u := by
    induction r with
    | zero => simp
    | succ r hr =>
      rw [pow_succ, ← mul_assoc, gt, hr, ← mul_assoc, ← weight_add,
        Nat.cast_succ, add_mul, one_mul, add_comm (x i)]
  have vanishes (a : S) (ha : a ∈ periodIdeal D n) (u v : S) : g (u * a * v) = 0 := by
    induction ha using TwoSidedIdeal.span_induction generalizing u v with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      rw [mul_assoc, sub_mul, one_mul, (torus_period_central D hp i v).eq, mul_sub,
        ← mul_assoc, map_sub, gp, period_weight D hp, one_mul, sub_self]
    | zero => rw [mul_zero, zero_mul, map_zero]
    | add _ _ _ _ h g' => rw [mul_add, add_mul, map_add, h, g', add_zero]
    | neg _ _ h => rw [mul_neg, neg_mul, map_neg, h, neg_zero]
    | left_absorb _ _ _ h => rw [← mul_assoc, h]
    | right_absorb _ _ _ h => rw [← mul_assoc, mul_assoc, h]
  let π := (reduce D n).toLinearMap
  have surj : Function.Surjective π := reduce_surjective D n
  have ker : LinearMap.ker π ≤ LinearMap.ker g := by
    intro a ha
    have h : reduce D n a = 0 := LinearMap.mem_ker.mp ha
    exact LinearMap.mem_ker.mpr (by
      simpa using vanishes a ((reduce_eq_zero D n a).mp h) 1 1)
  let f := LinearMap.liftOfSurjective surj ⟨g, ker⟩
  have hf (a : S) : f (reduce D n a) = g a :=
    LinearMap.equivOfSurjective_apply surj ker (m := a)
  exact ⟨f,hf⟩

include hp in
/-- Fundamental and arbitrary integral torus characters extend to linear forms
on the full reduced divided-power algebra. -/
theorem exists_reducedVermaCoefficient (x : ι → ℤ) :
    ∃ f : Reduced D n →ₗ[k] k, f 1 = 1 ∧ ∀ (u : Reduced D n) (i : ι),
      f (u * reduce D n (specialize D (torus D i))) = weight (D.param i) (x i) * f u := by
  obtain ⟨g,g1,gt⟩ := exists_vermaCoefficient D x
  obtain ⟨f,hf⟩ := vermaCoefficient_descends D hp x g gt
  refine ⟨f, by simpa using (hf 1).trans g1, ?_⟩
  intro u i
  obtain ⟨a,rfl⟩ := reduce_surjective D n u
  rw [← map_mul, hf, gt, hf]

/-- Toral monomials are grouplike also for negative exponents. -/
theorem smallTorus_groupLike (n : ℕ) (μ : ι →₀ ℤ) :
    IsGroupLikeElem k (smallTorus D n μ : Reduced D n) := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [smallTorus_zero, Subalgebra.coe_one]; exact .one
  | add μ ν h g => rw [smallTorus_add, Subalgebra.coe_mul]; exact h.mul g
  | single i a =>
    have one : IsGroupLikeElem k (smallTorus D n (Finsupp.single i 1) : Reduced D n) := by
      rw [smallTorus_single]
      exact (torus_groupLike D i).map (reduce D n)
    have inv : IsGroupLikeElem k (smallTorus D n (Finsupp.single i (-1)) : Reduced D n) := by
      let g : GroupLike k (Reduced D n) := ⟨_,one⟩
      have e : (smallTorus D n (Finsupp.single i (-1)) : Reduced D n) * g.val = 1 := by
        change (smallTorus D n (Finsupp.single i (-1)) : Reduced D n) *
          (smallTorus D n (Finsupp.single i 1) : Reduced D n) = 1
        rw [← Subalgebra.coe_mul, ← smallTorus_add, ← Finsupp.single_add, neg_add_cancel,
          Finsupp.single_zero, smallTorus_zero, Subalgebra.coe_one]
      have h := congrArg (· * (g⁻¹).val) e
      rw [mul_assoc, ← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one, mul_one,
        one_mul] at h
      rw [h]
      exact (g⁻¹).isGroupLikeElem_val
    induction a with
    | zero => rw [Finsupp.single_zero, smallTorus_zero, Subalgebra.coe_one]; exact .one
    | succ a h => rw [Finsupp.single_add, smallTorus_add, Subalgebra.coe_mul]; exact h.mul one
    | pred a h =>
      rw [sub_eq_add_neg, Finsupp.single_add, smallTorus_add, Subalgebra.coe_mul]
      exact h.mul inv

include hp in
/-- Each exponent can be read independently by a linear form on the quotient. -/
theorem exists_smallTorus_coordinate (i : ι) :
    ∃ f : Reduced D n →ₗ[k] k, ∀ μ : ι →₀ ℤ,
      f (smallTorus D n μ : Reduced D n) = weight (D.param i) (μ i) := by
  classical
  obtain ⟨f, h1, ht⟩ := exists_reducedVermaCoefficient D hp (Pi.single i 1)
  let P (μ : ι →₀ ℤ) := ∀ u : Reduced D n, f (u * (smallTorus D n μ : Reduced D n)) =
    weight (D.param i) (μ i) * f u
  have zero : P 0 := by intro u; simp
  have add (μ ν : ι →₀ ℤ) (h : P μ) (g : P ν) : P (μ+ν) := by
    intro u
    rw [smallTorus_add, Subalgebra.coe_mul, ← mul_assoc, g, h, ← mul_assoc,
      Finsupp.add_apply, add_comm, ← weight_add]
  have single (j : ι) : P (Finsupp.single j 1) := by
    intro u
    rw [smallTorus_single, ht]
    by_cases e : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne e, Finsupp.single_eq_of_ne (Ne.symm e)]
  have all (μ : ι →₀ ℤ) : P μ := by
    induction μ using Finsupp.induction_linear with
    | zero => exact zero
    | add μ ν h g => exact add μ ν h g
    | single j a =>
      have inv : P (Finsupp.single j (-1)) := by
        intro u
        have e := single j (u * (smallTorus D n (Finsupp.single j (-1)) : Reduced D n))
        rw [mul_assoc, ← Subalgebra.coe_mul, ← smallTorus_add, ← Finsupp.single_add,
          neg_add_cancel, Finsupp.single_zero, smallTorus_zero, Subalgebra.coe_one, mul_one] at e
        rw [e, ← mul_assoc, ← weight_add, ← Finsupp.add_apply, ← Finsupp.single_add,
          neg_add_cancel, Finsupp.single_zero, Finsupp.zero_apply, weight_zero, one_mul]
      induction a with
      | zero => rw [Finsupp.single_zero]; exact zero
      | succ a h => rw [Finsupp.single_add]; exact add _ _ h (single j)
      | pred a h => rw [sub_eq_add_neg, Finsupp.single_add]; exact add _ _ h inv
  exact ⟨f,fun μ => by simpa only [one_mul, h1, mul_one] using all μ 1⟩

variable [Fintype ι]
include hp

theorem smallTorusWord_injective : Function.Injective (smallTorusWord D n) := by
  intro a b h
  funext i
  obtain ⟨f,hf⟩ := exists_smallTorus_coordinate D hp i
  have e := congrArg (fun u : reducedSmall D n => f u.val) h
  simp only [smallTorusWord, hf,
    weight] at e
  exact Fin.ext ((hp i).pow_inj (a i).isLt (b i).isLt (Units.ext e))

theorem smallTorusWord_independent : LinearIndependent k (smallTorusWord D n) := by
  let g (a : ι → Fin n) : GroupLike k (Reduced D n) :=
    ⟨smallTorusWord D n a, smallTorus_groupLike D n _⟩
  have hg : Function.Injective g := fun a b h => smallTorusWord_injective D hp
    (Subtype.ext (congrArg GroupLike.val h))
  exact LinearIndependent.of_comp (reducedSmall D n).val.toLinearMap
    (linearIndep_groupLikeVal.comp g hg)

/-- Exact dimension of the toral factor. -/
theorem finrank_smallToralPart (hn : 0 < n) :
    finrank k (smallToralPart D n) = n ^ Fintype.card ι := by
  classical
  rw [← Subalgebra.finrank_toSubmodule, smallToralPart_span D n hn,
    finrank_span_eq_card (smallTorusWord_independent D hp)]
  simp

theorem toral_le_finrank_reducedSmall [Module.Finite k (reducedSmall D n)] :
    n ^ Fintype.card ι ≤ finrank k (reducedSmall D n) := by
  classical
  simpa using (smallTorusWord_independent D hp).fintype_card_le_finrank

end CatLib.QuantumGroup.Lusztig
