/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:27:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PeriodicExtension

/-! # Separation by congruences over an algebraic extension

Every nonzero element of the order divides a nonzero base scalar.
Locality prevents such a scalar from lying in all powers of a
uniformizer, even when the order is not Noetherian.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra.IsAlgebraic R K]

theorem cut_separates {O : Subalgebra R K} (a : Injective (algebraMap R K))
    (l : IsLocalHom (algebraMap R O)) {x y : O}
    (h : ∀ n, cutMap O n x = cutMap O n y) : x = y := by
  by_contra e
  have : Algebra.IsAlgebraic R O := O.isAlgebraic_iff.mp
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨c,hc,d⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) (x-y)).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr e))
  obtain ⟨t,b⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc b
  let j := algebraMap R O
  have m : j t ≠ 0 := by
    intro p
    apply b.ne_zero
    exact a ((congrArg (fun y : O => (y : K)) p).trans (map_zero _).symm)
  have v : x - y ∈ (maximalIdeal R ^ (k+1)).map j := Ideal.Quotient.eq.mp (h _)
  rw [b.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.map_span,image_singleton,
    Ideal.mem_span_singleton,map_pow] at v
  have z : j t ^ (k+1) ∣ j (u.val * t^k) := v.trans d
  rw [map_mul,map_pow,mul_comm (j u.val),pow_succ] at z
  obtain ⟨w,p⟩ := z
  rw [mul_assoc] at p
  have q : j u.val = j t * w := mul_left_cancel₀ (pow_ne_zero k m) p
  exact b.not_isUnit (l.map_nonunit t (isUnit_of_mul_isUnit_left
    (show IsUnit (j t * w) from q ▸ (u.isUnit.map j))))

end CatLib.Frobenius.Deformation
