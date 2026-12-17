/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:17:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.BialgebraTable
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Bialgebra.Equiv

/-! # Isomorphism equations for the structure constants in a basis -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent.BialgebraTable
open Module Coalgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {R A B ι : Type*} [CommRing R] [Ring A] [Ring B] [Bialgebra R A] [Bialgebra R B]
  (b : Basis ι R A) (c : Basis ι R B)

/-- Record all four bialgebra structure maps in coordinates. -/
def ofBasis : BialgebraTable ι R where
  unit i := b.repr 1 i
  mul i j l := b.repr (b i * b j) l
  counit i := Coalgebra.counit (R := R) (b i)
  comul i j l := (b.tensorProduct b).repr (Coalgebra.comul (b i)) (j,l)

/-- Row i contains the coefficients of the image of the i-th basis vector. -/
def entries (f : A →ₗ[R] B) (i j : ι) : R := c.repr (f (b i)) j

variable [Fintype ι]

theorem apply_repr (f : A →ₗ[R] B) (x : A) (j : ι) :
    ∑ i, b.repr x i * entries b c f i j = c.repr (f x) j := by
  have h := congrArg (fun t => c.repr (f t) j) (b.sum_repr x)
  simpa [-Basis.sum_repr, entries, map_sum, Finsupp.finsetSum_apply] using h

theorem mul_repr (x y : B) (j : ι) :
    ∑ a, ∑ l, c.repr x a * (c.repr y l * (ofBasis c).mul a l j) = c.repr (x*y) j := by
  have h := congrArg₂ (fun u v => c.repr (u*v) j) (c.sum_repr x) (c.sum_repr y)
  rw [Finset.sum_comm]
  simpa [-Basis.sum_repr, mul_left_comm, ofBasis, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, Finsupp.finsetSum_apply] using h

theorem comul_repr (f : A →ₗ[R] B) (i j l : ι) :
    ∑ a, entries b c f i a * (ofBasis c).comul a j l =
      (c.tensorProduct c).repr (Coalgebra.comul (f (b i))) (j,l) := by
  have h := congrArg (fun t => (c.tensorProduct c).repr (Coalgebra.comul t) (j,l)) (c.sum_repr (f (b i)))
  simpa [-Basis.sum_repr, ofBasis, entries, map_sum, Finsupp.finsetSum_apply] using h

theorem map_comul_repr (f : A →ₗ[R] B) (i j l : ι) :
    ∑ a, ∑ z, (ofBasis b).comul i a z * (entries b c f a j * entries b c f z l) =
      (c.tensorProduct c).repr (TensorProduct.map f f (Coalgebra.comul (b i))) (j,l) := by
  have h := congrArg (fun t => (c.tensorProduct c).repr (TensorProduct.map f f t) (j,l))
    ((b.tensorProduct b).sum_repr (Coalgebra.comul (R := R) (b i)))
  rw [Fintype.sum_prod_type] at h
  simpa [-Basis.sum_repr, ofBasis, entries, map_sum, Finsupp.finsetSum_apply, Basis.tensorProduct_apply,
    Basis.tensorProduct_repr_tmul_apply, mul_comm] using h

theorem counit_repr (f : A →ₗ[R] B) (i : ι) :
    ∑ a, entries b c f i a * (ofBasis c).counit a = Coalgebra.counit (R := R) (f (b i)) := by
  have h := congrArg (Coalgebra.counit (R := R)) (c.sum_repr (f (b i)))
  simpa [-Basis.sum_repr, ofBasis, entries, map_sum] using h

variable [DecidableEq ι]

theorem iso_entries (e : A ≃ₐc[R] B) :
    IsIso (ofBasis b) (ofBasis c) (entries b c e.toLinearEquiv.toLinearMap)
      (entries c b e.symm.toLinearEquiv.toLinearMap) where
  left i j := by
    change ∑ a, c.repr (e (b i)) a * _ = _
    rw [apply_repr]
    change b.repr (e.symm (e (b i))) j = _
    simp [Finsupp.single_apply]
  right i j := by
    change ∑ a, b.repr (e.symm (c i)) a * _ = _
    rw [apply_repr]
    change c.repr (e (e.symm (c i))) j = _
    simp [Finsupp.single_apply]
  unit i := by
    change ∑ a, b.repr 1 a * _ = _
    rw [apply_repr]
    exact congrArg (fun z => c.repr z i) (map_one e)
  mul i j l := by
    change ∑ a, b.repr (b i * b j) a * _ =
      ∑ a, ∑ z, c.repr (e (b i)) a * (c.repr (e (b j)) z * _)
    rw [apply_repr, mul_repr]
    exact congrArg (fun z => c.repr z l) (map_mul e (b i) (b j))
  counit i := by
    rw [counit_repr]
    exact CoalgHomClass.counit_comp_apply e _
  comul i j l := by
    rw [comul_repr, map_comul_repr]
    exact congrArg (fun t => (c.tensorProduct c).repr t (j,l))
      (CoalgHomClass.map_comp_comul_apply e (b i)).symm

theorem equivalent_of_equiv (e : A ≃ₐc[R] B) : Equivalent (ofBasis b) (ofBasis c) :=
  ⟨_, _, iso_entries b c e⟩

end CatLib.ScalarDescent.BialgebraTable
