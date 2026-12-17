/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:27:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Reduction
public import CatLib.HopfAlgebra.WittBialgebraLift

/-! # The bialgebra on the special fiber

Matching bases give a linear equivalence on extension of scalars. A
multiplicative reduction respecting the coproduct and counit upgrades
this to a bialgebra equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {R k A H : Type*} [CommRing R] [Field k] [Algebra R k]
    [Ring A] [Bialgebra R A] [Ring H] [Bialgebra k H] {t : R}
    {r : Reduction (algebraMap R k) A H}

theorem tensors_surjective (h : Residue (algebraMap R k) t) :
    Function.Surjective (TensorProduct.mk R k A 1) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,map_add _ _ _⟩
  | tmul a b =>
    obtain ⟨a,rfl⟩ := h.surjective a
    exact ⟨a • b, by rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]⟩

/-- The reduction data identifies the scalar extension with H. -/
theorem specialFiberEquiv (h : Residue (algebraMap R k) t)
    (one : r.f 1 = 1) (mul : ∀ x y, r.f (x*y) = r.f x * r.f y)
    (eps : ∀ x, algebraMap R k (counit (R := R) x) = counit (R := k) (r.f x))
    (cop : ∀ x, (r.tensor r).f (comul (R := R) x) = comul (R := k) (r.f x)) :
    Nonempty (k ⊗[R] A ≃ₐc[k] H) := by
  let F := (r.b.baseChange k).equiv r.c (Equiv.refl r.ι)
  have eval (x : A) : F ((1 : k) ⊗ₜ[R] x) = r.f x := by
    rw [← r.b.sum_repr x]
    have basis (i : r.ι) : F ((1 : k) ⊗ₜ[R] r.b i) = r.c i := by
      rw [← Basis.baseChange_apply]
      exact Basis.equiv_apply _ _ _ _
    have eq (a : R) (i : r.ι) : F ((1 : k) ⊗ₜ[R] (a • r.b i)) = algebraMap R k a • r.c i := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ← basis, ← map_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [TensorProduct.tmul_sum, map_sum, eq, map_smulₛₗ, r.red]
  have unital : F 1 = 1 := by rw [Algebra.TensorProduct.one_def, eval, one]
  have multiplicative (a b : k ⊗[R] A) : F (a*b) = F a * F b := by
    obtain ⟨a,rfl⟩ := tensors_surjective h a
    obtain ⟨b,rfl⟩ := tensors_surjective h b
    simp only [TensorProduct.mk_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,eval,mul]
  let e := AlgEquiv.ofLinearEquiv F unital multiplicative
  refine ⟨BialgEquiv.ofAlgEquiv e (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)⟩
  · obtain ⟨a,rfl⟩ := tensors_surjective h a
    change counit (R := k) (F ((1 : k) ⊗ₜ[R] a)) = counit (R := k) ((1 : k) ⊗ₜ[R] a)
    rw [eval, ← eps, TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.smul_def,mul_one]
  · obtain ⟨a,rfl⟩ := tensors_surjective h a
    change TensorProduct.map F.toLinearMap F.toLinearMap (comul (R := k) ((1 : k) ⊗ₜ[R] a)) =
      comul (R := k) (F ((1 : k) ⊗ₜ[R] a))
    rw [eval, ← cop, TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    generalize comul (R := R) a = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul x y =>
      simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearEquiv.coe_coe, eval, Reduction.tensor_tmul]

end CatLib.HopfLifting
