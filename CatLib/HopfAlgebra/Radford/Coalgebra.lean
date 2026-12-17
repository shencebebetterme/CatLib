/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:38:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Multiplication

/-! # Coalgebra of the Radford coinvariants

The Radford projection is a surjective coalgebra map when its image is
equipped with the projected coproduct. These constructions allow arbitrary dimensions and semiring scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
variable {k A K : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "p" => projection i π
local notation "B" => LinearMap.range (projection i π)
local notation "q" => LinearMap.rangeRestrict (projection i π)

include split in
/-- A right K-invariant map factors through the Radford projection. -/
theorem invariant_projection {V : Type*} [AddCommMonoid V] [Module k V] (f : A →ₗ[k] V)
    (hf : ∀ (x : A) (h : K), f (x * i h) = (counit (R := k) h) • f x) (a : A) :
    f ((p) a) = f a := by
  obtain ⟨t,rfl⟩ := multiply_surjective i π a
  induction t with
  | tmul b h =>
    rw [multiply_tmul, projection_mul_inclusion i π split, map_smul, hf,
      projection_of_coinvariant i π ((mem_range_iff_coaction i π split b).mp b.property)]
  | add b c hb hc => simp only [map_add, hb, hc]

include split in
/-- The counit is unchanged by the Radford projection. -/
theorem counit_projection (a : A) : counit (R := k) ((p) a) = counit (R := k) a := by
  apply invariant_projection i π split (counit (R := k))
  intro x h
  rw [Bialgebra.counit_mul, CoalgHomClass.counit_comp_apply, smul_eq_mul, mul_comm]

/-- Project both legs of the coproduct. -/
def projectedComul : A →ₗ[k] B ⊗[k] B := TensorProduct.map (q) (q) ∘ₗ comul

include split in
theorem projectedComul_projection (a : A) : projectedComul i π ((p) a) = projectedComul i π a := by
  apply invariant_projection i π split (projectedComul i π)
  intro x h
  let s := ℛ k h
  let r := ℛ k x
  have pt (x : A) (z : K) : (q) (x * i z) = counit (R := k) z • (q) x :=
    Subtype.ext (projection_mul_inclusion i π split x z)
  change TensorProduct.map (q) (q) (comul (x * i h)) = _ • TensorProduct.map (q) (q) (comul x)
  rw [← (r.mul (s.induced i)).eq, ← r.eq, map_sum, map_sum]
  simp only [Repr.mul_index, Repr.induced_index, Repr.mul_left, Repr.induced_left, Function.comp_apply,
    Repr.mul_right, Repr.induced_right, Finset.sum_product, TensorProduct.map_tmul, pt, smul_tmul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let L := LinearMap.toSpanSingleton k _ ((q) (r.left j) ⊗ₜ[k] (q) (r.right j))
  change (∑ z ∈ s.index, L (counit (R := k) (s.left z) * counit (s.right z))) = L (counit h)
  rw [← map_sum]
  apply congrArg L
  have e := congrArg (counit (R := k)) (sum_counit_smul s)
  simpa only [map_sum, map_smul, smul_eq_mul] using e

/-- The ordinary underlying coalgebra on p(A). The lack of multiplicativity
of this coproduct in ordinary vector spaces is accounted for by the braiding. -/
@[instance_reducible] def coalgebra : Coalgebra k B where
  comul := projectedComul i π ∘ₗ (B).subtype
  counit := counit ∘ₗ (B).subtype
  coassoc := by
    apply LinearMap.ext
    intro b
    obtain ⟨a,ha⟩ := b.property
    have eq : (q) a = b := Subtype.ext ha
    subst b
    let Δ := projectedComul i π ∘ₗ (B).subtype
    have nat₁ (t : A ⊗[k] A) : Δ.rTensor B (TensorProduct.map (q) (q) t) =
        TensorProduct.map (TensorProduct.map (q) (q)) (q) (comul.rTensor A t) := by
      induction t with
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        exact congrArg (· ⊗ₜ[k] (q) y) (projectedComul_projection i π split x)
      | add x y hx hy => simp only [map_add,hx,hy]
    have nat₂ (t : A ⊗[k] A) : Δ.lTensor B (TensorProduct.map (q) (q) t) =
        TensorProduct.map (q) (TensorProduct.map (q) (q)) (comul.lTensor A t) := by
      induction t with
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul]
        exact congrArg ((q) x ⊗ₜ[k] ·) (projectedComul_projection i π split y)
      | add x y hx hy => simp only [map_add,hx,hy]
    change TensorProduct.assoc k B B B (Δ.rTensor B (projectedComul i π ((p) a))) =
      Δ.lTensor B (projectedComul i π ((p) a))
    rw [projectedComul_projection i π split]
    change TensorProduct.assoc k B B B (Δ.rTensor B (TensorProduct.map (q) (q) (comul a))) = _
    rw [nat₁, ← TensorProduct.map_map_assoc, coassoc_apply]
    exact (nat₂ _).symm
  rTensor_counit_comp_comul := by
    ext1 b
    obtain ⟨a,ha⟩ := b.property
    have eq : (q) a = b := Subtype.ext ha
    subst b
    let counitB := counit (R := k) ∘ₗ (B).subtype
    have nat (t : A ⊗[k] A) : counitB.rTensor B (TensorProduct.map (q) (q) t) =
        (q).lTensor k (counit.rTensor A t) := by
      induction t with
      | tmul x y => exact congrArg (· ⊗ₜ[k] (q) y) (counit_projection i π split x)
      | add x y hx hy => simp only [map_add,hx,hy]
    change counitB.rTensor B (projectedComul i π ((p) a)) = _
    rw [projectedComul_projection i π split]
    exact (nat _).trans (by rw [Coalgebra.rTensor_counit_comul]; rfl)
  lTensor_counit_comp_comul := by
    ext1 b
    obtain ⟨a,ha⟩ := b.property
    have eq : (q) a = b := Subtype.ext ha
    subst b
    let counitB := counit (R := k) ∘ₗ (B).subtype
    have nat (t : A ⊗[k] A) : counitB.lTensor B (TensorProduct.map (q) (q) t) =
        (q).rTensor k (counit.lTensor A t) := by
      induction t with
      | tmul x y => exact congrArg ((q) x ⊗ₜ[k] ·) (counit_projection i π split y)
      | add x y hx hy => simp only [map_add,hx,hy]
    change counitB.lTensor B (projectedComul i π ((p) a)) = _
    rw [projectedComul_projection i π split]
    exact (nat _).trans (by rw [Coalgebra.lTensor_counit_comul]; rfl)

/-- The Radford projection as a surjective coalgebra morphism onto the coinvariants. -/
def projectionCoalgHom : letI := coalgebra i π split; A →ₗc[k] B := by
  letI := coalgebra i π split
  exact { (q) with
    counit_comp := LinearMap.ext fun a => counit_projection i π split a
    map_comp_comul := LinearMap.ext fun a => (projectedComul_projection i π split a).symm }

theorem projectionCoalgHom_surjective : Function.Surjective (projectionCoalgHom i π split) :=
  LinearMap.surjective_rangeRestrict _

end CatLib.RadfordBiproduct

