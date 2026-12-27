/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:39:27 +08:00
-/
module

public import CatLib.RingTheory.Frobenius.Copairing
public import Mathlib.RingTheory.Coalgebra.IsFrobenius

/-! # The coproduct determined by a perfect Frobenius form

The inverse copairing of the multiplication pairing determines a unique
compatible coproduct on any finite projective algebra. We work directly
with Mathlib's coalgebra and Frobenius equations.
-/

@[expose] public section
noncomputable section
namespace Frobenius
open Coalgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ι : Type*} [Fintype ι]

/-- The coproduct obtained by multiplying the first leg of the copairing. -/
def coproduct (R : Type*) [CommRing R] [Algebra R A] (p q : ι → A) : A →ₗ[R] A ⊗[R] A :=
  (LinearMap.mulRight R (∑ i, p i ⊗ₜ[R] q i)) ∘ₗ (TensorProduct.mk R A A).flip 1

variable (ε : A →ₗ[R] R) (p q : ι → A)
    (h : ∀ a, ∑ i, ε (a * p i) • q i = a) (g : ∀ a, ∑ i, ε (q i * a) • p i = a)

theorem coproduct_apply (a : A) :
    coproduct R p q a = ∑ i, (a * p i) ⊗ₜ[R] q i := by
  simp [coproduct, Finset.mul_sum]

include h g in
theorem coproduct_mul (a b : A) :
    coproduct R p q (a * b) = ∑ i, (a * p i) ⊗ₜ[R] (q i * b) := by
  let e := ∑ i, p i ⊗ₜ[R] q i
  change ((a*b) ⊗ₜ[R] (1 : A)) * e = _
  rw [show (a*b) ⊗ₜ[R] (1 : A) = (a ⊗ₜ[R] (1 : A)) * (b ⊗ₜ[R] (1 : A)) by simp,
    mul_assoc, central_sum_of_dual_sums ε p q h g b]
  simp [Finset.sum_mul,Finset.mul_sum]

/-- Coassociativity follows by splitting the product in the middle tensor leg. -/
@[instance_reducible] def coalgebraOfDualSums
    (h : ∀ a, ∑ i, ε (a * p i) • q i = a) (g : ∀ a, ∑ i, ε (q i * a) • p i = a) :
    Coalgebra R A where
  counit := ε
  comul := coproduct R p q
  coassoc := by
    ext a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, coproduct_apply]
    simp only [LinearEquiv.coe_coe, map_sum,LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    simp_rw [coproduct_mul ε p q h g a, coproduct_apply, tmul_sum, sum_tmul, map_sum, assoc_tmul]
    exact Finset.sum_comm
  rTensor_counit_comp_comul := by
    ext a
    simp only [LinearMap.comp_apply, coproduct_apply, map_sum, LinearMap.rTensor_tmul,
      TensorProduct.mk_apply]
    conv_rhs => rw [← h a,tmul_sum]
    simp [tmul_smul, smul_tmul']
  lTensor_counit_comp_comul := by
    ext a
    rw [LinearMap.comp_apply, ← one_mul a, coproduct_mul ε p q h g]
    simp only [one_mul, map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply]
    conv_rhs => rw [← g a,sum_tmul]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_tmul,smul_eq_mul,mul_one]

theorem isFrobenius_of_dual_sums :
    letI := coalgebraOfDualSums ε p q h g
    Coalgebra.IsFrobenius R A := by
  let := coalgebraOfDualSums ε p q h g
  constructor
  ext a b
  change (LinearMap.mul' R A).lTensor A (TensorProduct.assoc R A A A
    (coproduct R p q a ⊗ₜ[R] b)) =
    (LinearMap.mul' R A).rTensor A ((TensorProduct.assoc R A A A).symm
      (a ⊗ₜ[R] coproduct R p q b))
  rw [coproduct_apply, ← one_mul b, coproduct_mul ε p q h g]
  simp [sum_tmul,tmul_sum]

/-- One contraction identity already determines the coproduct. Expand
the second leg of Δ(a), and use the Frobenius identity on a ⊗ pᵢ. -/
theorem comul_eq_of_dual_sums [Coalgebra R A] [IsFrobenius R A]
    (hp : ∀ a, ∑ i, counit (R := R) (a * p i) • q i = a) :
    (comul : A →ₗ[R] A ⊗[R] A) = coproduct R p q := by
  ext a
  obtain ⟨n,u,v,e⟩ := TensorProduct.exists_sum_tmul_eq (comul (R := R) a)
  have contract (b : A) : ∑ i, counit (R := R) (v i * b) • u i = a * b := by
    simpa [e, sum_tmul, IsFrobenius.left_def] using
      congr(TensorProduct.rid R A ((counit (R := R)).lTensor A
        ($IsFrobenius.left_eq_comul_comp_mul' (a ⊗ₜ[R] b))))
  rw [e, coproduct_apply]
  calc
    _ = ∑ j, ∑ i, counit (R := R) (v j * p i) • (u j ⊗ₜ[R] q i) := by
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← tmul_smul, ← tmul_sum, hp]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [smul_tmul', ← sum_tmul, contract]

/-- Perfect multiplication pairings on finite projective algebras give
exactly one compatible Frobenius comultiplication. -/
theorem existsUnique_comul [Module.Finite R A] [Module.Projective R A]
    (he : Function.Bijective ((LinearMap.mul R A).compr₂ ε)) :
    ∃! Δ : A →ₗ[R] A ⊗[R] A, ∃ C : Coalgebra R A,
      C.comul = Δ ∧ C.counit = ε ∧ @IsFrobenius R A _ _ _ _ _ C.toCoalgebraStruct := by
  obtain ⟨n,p,q,h,g⟩ := exists_dual_sums ε he
  refine ⟨coproduct R p q,⟨coalgebraOfDualSums ε p q h g,rfl,rfl,
    isFrobenius_of_dual_sums ε p q h g⟩,?_⟩
  rintro Δ ⟨C,rfl,rfl,hC⟩
  exact comul_eq_of_dual_sums p q h

end Frobenius
