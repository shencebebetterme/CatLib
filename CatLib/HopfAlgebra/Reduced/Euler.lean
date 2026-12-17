/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:16:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Reduced.Infinitesimal
public import CatLib.HopfAlgebra.Functions.Tangent
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! # An Euler derivation at the identity of a commutative bialgebra (EGNO 5.10.5) -/

@[expose] public section
noncomputable section
namespace CatLib.HopfReduction
open Module WithConv
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [CommRing A] [Bialgebra k A]

local notation "ε" => Bialgebra.counitAlgHom k A
local notation "I" => RingHom.ker (Bialgebra.counitAlgHom k A)
local notation "η" => Algebra.linearMap k A

variable (k A) in
/-- Lift the cotangent class of `x - ε(x)` linearly back to the augmentation ideal. -/
theorem exists_tangent :
    ∃ d : A →ₗ[k] A, (∀ x y, d (x*y) = ε x • d y + ε y • d x) ∧
      (∀ x, d x ∈ I) ∧ ∀ x ∈ I, d x - x ∈ I ^ 2 := by
  let q := (Ideal.Quotient.mkₐ k (I ^ 2)).toLinearMap
  obtain ⟨t, ht⟩ := q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective k _))
  let δ := LinearMap.id (R := k) (M := A) - η ∘ₗ (ε).toLinearMap
  have delta (x : A) : δ x = x - algebraMap k A (ε x) := rfl
  have mem (x : A) : δ x ∈ I := RingHom.mem_ker.mpr (by simp [delta])
  let d := t ∘ₗ q ∘ₗ δ
  have he (x : A) : d x - δ x ∈ I ^ 2 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (d x - δ x) = 0
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun ht (q (δ x))
  refine ⟨d, ?_, ?_, ?_⟩
  · intro x y
    have mul : δ (x*y) = δ x * δ y + ε x • δ y + ε y • δ x := by
      simp only [delta, map_mul, Algebra.smul_def]
      ring
    have hz : q (δ x * δ y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <| by
      rw [pow_two]
      exact Ideal.mul_mem_mul (mem x) (mem y)
    simp only [d, LinearMap.comp_apply, mul, map_add, map_smul, hz, zero_add]
  · intro x
    exact ((I).sub_mem_iff_left (mem x)).mp (Ideal.pow_le_self two_ne_zero (he x))
  · intro x hx
    have hz : ε x = 0 := hx
    simpa [delta, hz] using he x

section Translation
variable (d : A →ₗ[k] A) (hd : ∀ x y, d (x*y) =
  Bialgebra.counitAlgHom k A x • d y + Bialgebra.counitAlgHom k A y • d x)

/-- Left translation extends any tangent vector with coefficients in A to a derivation. -/
def invariantDerivation : Derivation k A A :=
  Derivation.mk' (toConv LinearMap.id * toConv d).ofConv fun x y => by
    have h := conv_leibniz (AlgHom.id k A) (1 : WithConv (A →ₗ[k] A)).ofConv d
      (fun a b => by
        change d (a*b) = algebraMap k A (ε a) * d b + d a * algebraMap k A (ε b)
        rw [hd, Algebra.smul_def (ε a) (d b), Algebra.smul_def (ε b) (d a), mul_comm (d a)]) x y
    dsimp only [toConv_ofConv] at h
    rw [mul_one] at h
    exact h.trans (congrArg (x * _ + ·) (mul_comm _ y))

theorem invariantDerivation_mod_square (hm : ∀ x, d x ∈ I) (x : A) :
    invariantDerivation d hd x - d x ∈ I ^ 2 := by
  let i := toConv (LinearMap.id : A →ₗ[k] A)
  have h : invariantDerivation d hd x - d x = ((i - 1) * toConv d) x := by
    rw [sub_mul, one_mul]
    rfl
  rw [h, pow_two, LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := k) x = z
  induction z with
  | tmul a b =>
    have ha : a - algebraMap k A (ε a) ∈ I := RingHom.mem_ker.mpr (by simp)
    exact Ideal.mul_mem_mul ha (hm b)
  | add u v hu hv => rw [map_add, map_add]; exact add_mem hu hv

/-- For a tangent vector valued in the augmentation ideal, expand the translated
derivation in a basis of its image. Every coefficient is itself a derivation. -/
theorem invariantDerivation_nilpotent [CharZero k] (hm : ∀ x, d x ∈ I) (x : A)
    (hx : IsNilpotent x) : invariantDerivation d hd x ∈ nilradical A * I := by
  let b := Basis.ofVectorSpace k d.range
  let t := d.rangeRestrict.lTensor A (Coalgebra.comul (R := k) x)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  let m := LinearMap.mul' k A ∘ₗ d.range.subtype.lTensor A
  have ht : invariantDerivation d hd x = m t := by
    change LinearMap.mul' k A (d.lTensor A (Coalgebra.comul x)) = _
    dsimp only [t, m, LinearMap.comp_apply]
    rw [← LinearMap.lTensor_comp_apply]
    rfl
  rw [ht, ← e.symm_apply_apply t, show e.symm (e t) = _ from
    TensorProduct.equivFinsuppOfBasisRight_symm_apply b (e t), Finsupp.sum, map_sum]
  apply Ideal.sum_mem
  intro i _
  obtain ⟨a, ha⟩ := (b i).prop
  have hb : (b i : A) ∈ I := ha ▸ hm a
  refine Ideal.mul_mem_mul ?_ hb
  let c := b.coord i ∘ₗ d.rangeRestrict
  have hc : ∀ a b, (η ∘ₗ c) (a*b) = ε a • (η ∘ₗ c) b + ε b • (η ∘ₗ c) a := by
    intro a b
    have hd' : d.rangeRestrict (a*b) = ε a • d.rangeRestrict b + ε b • d.rangeRestrict a :=
      Subtype.ext (hd a b)
    simp only [c, LinearMap.comp_apply, hd', map_add, map_smul]
  have he : e t i = invariantDerivation (η ∘ₗ c) hc x := by
    rw [show e t i = _ from TensorProduct.equivFinsuppOfBasisRight_apply b t i]
    change TensorProduct.rid k A ((b.coord i).lTensor A
      (d.rangeRestrict.lTensor A (Coalgebra.comul x))) =
        LinearMap.mul' k A ((η ∘ₗ c).lTensor A (Coalgebra.comul x))
    rw [← LinearMap.lTensor_comp_apply]
    generalize Coalgebra.comul (R := k) x = z
    induction z with
    | tmul a p =>
      change c p • a = a * algebraMap k A (c p)
      rw [Algebra.smul_def, mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [he]
  exact mem_nilradical.mpr (derivation_nilpotent (invariantDerivation (η ∘ₗ c) hc) hx)

end Translation

variable (k) in
/-- In characteristic zero, nilpotents on a Noetherian affine monoid vanish
in a neighborhood of its identity element. -/
theorem vanishes_near_one [CharZero k] [IsNoetherianRing A] {x : A} (hx : IsNilpotent x) :
    ∃ s : A, ε s = 1 ∧ s * x = 0 := by
  obtain ⟨d, hd, hm, he⟩ := exists_tangent k A
  have h (y : A) (hy : y ∈ I) : invariantDerivation d hd y - y ∈ I ^ 2 := by
    simpa only [sub_add_sub_cancel] using
      (I ^ 2).add_mem (invariantDerivation_mod_square d hd hm y) (he y hy)
  obtain ⟨s, hs, hx⟩ := exists_annihilator I (invariantDerivation d hd) h
    (by exact nilradical_le_prime (I) (H := RingHom.ker_isPrime _)) (invariantDerivation_nilpotent d hd hm) hx
  exact ⟨s, by
    change ε (1 - s) = 0 at hs
    rw [map_sub, map_one, sub_eq_zero] at hs
    exact hs.symm, hx⟩

end CatLib.HopfReduction
