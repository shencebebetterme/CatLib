/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:19:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.TableEquiv
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # Scalar extension of bialgebra tables

All coordinate formulas hold for a homomorphism out of an arbitrary
commutative ring. In particular the specialization may have nonzero kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.BialgebraTable
open Module TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {R A ι : Type*} [CommRing R] [Ring A]
  (k : Type*) [Field k] [Algebra R k]

omit [CommRing R] in
@[ext] theorem ext {x y : BialgebraTable ι R} (h₁ : ∀ i, x.unit i = y.unit i)
    (hm : ∀ i j l, x.mul i j l = y.mul i j l) (he : ∀ i, x.counit i = y.counit i)
    (hd : ∀ i j l, x.comul i j l = y.comul i j l) : x = y := by
  have a := funext h₁
  have b := funext fun i => funext fun j => funext (hm i j)
  have c := funext he
  have d := funext fun i => funext fun j => funext (hd i j)
  cases x; cases y
  congr

section
variable [Bialgebra R A] (b : Basis ι R A)

theorem baseChange_repr (x : A) (i : ι) :
    (b.baseChange k).repr ((1 : k) ⊗ₜ[R] x) i = algebraMap R k (b.repr x i) := by
  rw [Basis.baseChange_repr_tmul, Algebra.algebraMap_eq_smul_one]

theorem baseChange_tensor_repr (x : A ⊗[R] A) (j l : ι) :
    ((b.baseChange k).tensorProduct (b.baseChange k)).repr
      (AlgebraTensorModule.tensorTensorTensorComm R k R k k k A A
        (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[R] x)) (j,l) =
      algebraMap R k ((b.tensorProduct b).repr x (j,l)) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [tmul_add, map_add, Finsupp.add_apply, ha, hb]
  | tmul x y =>
    change ((b.baseChange k).tensorProduct (b.baseChange k)).repr
      (((1 : k) ⊗ₜ[R] x) ⊗ₜ[k] ((1 : k) ⊗ₜ[R] y)) (j,l) = _
    simp only [Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, baseChange_repr, map_mul]

theorem ofBasis_baseChange :
    ofBasis (b.baseChange k) = (ofBasis b).map (algebraMap R k) := by
  apply ext
  · exact baseChange_repr k b 1
  · intro i j l
    change (b.baseChange k).repr (b.baseChange k i * b.baseChange k j) l = _
    rw [Basis.baseChange_apply, Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
    exact baseChange_repr k b _ _
  · intro i
    change Coalgebra.counit (R := k) (b.baseChange k i) = _
    rw [Basis.baseChange_apply, TensorProduct.counit_tmul, Bialgebra.counit_one]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  · intro i j l
    change ((b.baseChange k).tensorProduct (b.baseChange k)).repr
      (Coalgebra.comul (b.baseChange k i)) (j,l) = _
    rw [Basis.baseChange_apply, TensorProduct.comul_tmul, Bialgebra.comul_one]
    exact baseChange_tensor_repr k b _ _ _

end

theorem baseChange_antipode [HopfAlgebra R A] (b : Basis ι R A) (i j : ι) :
    (b.baseChange k).repr (HopfAlgebra.antipode k (b.baseChange k i)) j =
      algebraMap R k (b.repr (HopfAlgebra.antipode R (b i)) j) := by
  rw [Basis.baseChange_apply, TensorProduct.antipode_def, AlgebraTensorModule.map_tmul,
    HopfAlgebra.antipode_one]
  exact baseChange_repr k b _ _

end CatLib.ScalarDescent.BialgebraTable
