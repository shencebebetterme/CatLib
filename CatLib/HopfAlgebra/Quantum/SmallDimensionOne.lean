/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:08:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SmallDimensionVerma
public import CatLib.HopfAlgebra.Quantum.SmallAugmentation
import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningSpanning

/-! # Verma coefficients on the quantum Frobenius quotient

At a multiple of the period the ordinary generators act on the highest
coefficient through the augmentation. For a lowering generator on the right
this follows by commuting through the positive factor of the triangular
span. Thus the coefficient descends to the period-one quotient, where it
detects all the Cartan generators.
-/

public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Coalgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "S" => Specialized D

variable (f : Specialized D →ₗ[k] k)
  (tor : ∀ (u : Specialized D) i, f (u * specialize D (torus D i)) = f u)
  (pos : ∀ (u : Specialized D) i a, f (u * dp D .pos i (a+1)) = 0)
  (neg : ∀ (u : Specialized D) i a, f (dp D .neg i (a+1) * u) = 0)

include tor in
private theorem tor_inv (u : S) (i : ι) : f (u * specialize D (torusInv D i)) = f u := by
  have e : specialize D (torusInv D i) * specialize D (torus D i) = 1 :=
    (generator_relations D).inv_left i
  rw [← tor (u * _) i, mul_assoc, e, mul_one]

include tor pos in
private theorem pos_lower (u : S) (i j : ι) (a : ℕ) :
    f (u * dp D .pos j (a+1) * dp D .neg i 1) = 0 := by
  rw [mul_assoc]
  by_cases hij : j = i
  · subst j
    cases a with
    | zero =>
      have e := dp_pos_one_mul_neg D i 0
      rw [Nat.zero_add, dp_zero, one_mul, Nat.cast_zero, neg_zero] at e
      rw [e, mul_add, map_add, ← mul_assoc, pos, zero_add]
      simp only [factor, neg_zero, weight_zero, one_smul, mul_smul_comm, mul_sub,
        map_smul, map_sub, tor, tor_inv D f tor, sub_self, smul_zero]
    | succ a =>
      rw [dp_straightening, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [← mul_assoc, show a+1+1-b = (a+1-b)+1 by omega, pos]
  · rw [dp_cross D hij, ← mul_assoc, pos]

include tor pos neg in
private theorem right_lower (u : S) (i : ι) : f (u * dp D .neg i 1) = 0 := by
  have positive {e : S} (he : e ∈ rootPart D .pos) (a : S)
      (ha : f (a * dp D .neg i 1) = 0) : f (a * e * dp D .neg i 1) = 0 := by
    revert a
    refine rootPart_induction D .pos (P := fun z => ∀ a, f (a * dp D .neg i 1) = 0 →
      f (a * z * dp D .neg i 1) = 0) he ?_ ?_ ?_ ?_
    · intro a ha; rw [mul_one, ha]
    · intro c e h a ha; rw [mul_smul_comm, smul_mul_assoc, map_smul, h a ha, smul_zero]
    · intro e e' h g a ha; rw [mul_add, add_mul, map_add, h a ha, g a ha, add_zero]
    · intro j n e h a ha
      rw [← mul_assoc]
      apply h
      cases n with
      | zero => rw [dp_zero, mul_one, ha]
      | succ n => exact pos_lower D f tor pos a i j n
  have negative {a : S} (ha : a ∈ rootPart D .neg) (b : S)
      (hb : f b = 0) : f (a * b) = 0 := by
    refine rootPart_induction D .neg (P := fun z => f (z * b) = 0) ha ?_ ?_ ?_ ?_
    · rw [one_mul, hb]
    · intro c a h; rw [smul_mul_assoc, map_smul, h, smul_zero]
    · intro a a' h g; rw [add_mul, map_add, h, g, add_zero]
    · intro j n a h
      cases n with
      | zero => rw [dp_zero, one_mul, h]
      | succ n => rw [mul_assoc, neg]
  have hu : u ∈ triangularSpan D := by rw [triangularSpan_eq_top]; exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,b,hb,e,he,rfl⟩ := hz
    apply positive he
    rw [mul_assoc]
    apply negative ha
    obtain ⟨t,_,ht⟩ := (toralPart_slide D .neg i 1 hb).1
    rw [ht]
    exact neg t i 0
  | zero => rw [zero_mul, map_zero]
  | add _ _ _ _ h g => rw [add_mul, map_add, h, g, add_zero]
  | smul _ _ _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]

include tor pos neg in
private theorem right_small {y : S} (hy : y ∈ small D) (u : S) :
    f (u * y) = specializedAugmentation D y * f u := by
  obtain ⟨a,rfl⟩ := hy
  change f (u * fromOrdinary D a) = specializedAugmentation D (fromOrdinary D a) * f u
  induction ((adjoin_range_gen D).ge ⟨⟩ : a ∈ Algebra.adjoin k (Set.range (gen D)))
      using Algebra.adjoin_induction generalizing u with
  | mem a ha =>
    obtain ⟨a,rfl⟩ := ha
    rw [fromOrdinary_gen, augmentation_generator]
    cases a with
    | K i => exact (tor u i).trans (one_mul _).symm
    | Kinv i => exact (tor_inv D f tor u i).trans (one_mul _).symm
    | E i => exact (pos u i 0).trans (zero_mul _).symm
    | F i => exact (right_lower D f tor pos neg u i).trans (zero_mul _).symm
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul, Algebra.algebraMap_self_apply]
  | add _ _ _ _ h g => rw [map_add, mul_add, map_add, h, g, map_add, add_mul]
  | mul _ _ _ _ h g =>
    rw [map_mul (fromOrdinary D), ← mul_assoc, g, h, map_mul, ← mul_assoc,
      mul_comm (specializedAugmentation D _)]

variable [CharZero k] {l : ℕ} (odd : Odd l) (hl : 1 < l) (hp : ∀ i, IsPrimitiveRoot (D.param i) l)
    (hedge : ∀ i j, i ≠ j → D.mult i j < l)
include odd hl hp hedge

/-- The Verma functional at the weight with all coordinates equal to the
period separates the order-`l` Cartan generators from zero in the quotient. -/
theorem exists_reducedOneVermaCoefficient :
    ∃ g : Reduced D 1 →ₗ[k] k, g 1 = 1 ∧
      ∀ i, g (reduce D 1 (toralBinomial D i 0 l)) = 1 := by
  obtain ⟨f,h1,ht,_,he,hf,hb⟩ := exists_vermaCoefficient_full D (fun _ => l)
  have tr (u : S) (i : ι) : f (u * specialize D (torus D i)) = f u := by
    rw [ht, weight, zpow_natCast, (hp i).pow_eq_one, Units.val_one, one_mul]
  let π := (reduce D 1).toLinearMap
  have surj : Function.Surjective π := reduce_surjective D 1
  have ker : LinearMap.ker π ≤ LinearMap.ker f := by
    intro a ha
    have h : reduce D 1 a = 0 := LinearMap.mem_ker.mp ha
    rw [reduce_one_eq_zero_iff_left D odd hl hp hedge] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro u _ y hy
      rw [LinearMap.mem_ker, right_small D f tr he hf hy.1,
        show specializedAugmentation D y = 0 from hy.2, zero_mul]
    · exact fun _ _ h g => add_mem h g
  let g := LinearMap.liftOfSurjective surj ⟨f, ker⟩
  have e (a : S) : g (reduce D 1 a) = f a :=
    LinearMap.equivOfSurjective_apply surj ker (m := a)
  exact ⟨g,by simpa using (e 1).trans h1,fun i => (e _).trans (hb i l rfl)⟩

end CatLib.QuantumGroup.Lusztig
