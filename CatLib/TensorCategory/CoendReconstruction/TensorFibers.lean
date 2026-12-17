/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:12:47 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.EmptyTensorFiber
public import CatLib.TensorCategory.CoendReconstruction.RingFiberPair
public import CatLib.TensorCategory.Classification

/-! # Cochains of the forgetful functor of comodules (EGNO 7.22.3)

In degree `n` the functor tensors the fibers of an actual ordered tuple of
`n` objects. The empty product is the field. Repeated exterior coends
identify natural endomorphisms with all linear functionals on the tensor
power of the coefficient coalgebra, without a dimension bound on it.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C]

/-- Ordered tuples, including the unique empty tuple. -/
def Tuple (C : Type (u+1)) : ℕ → Type (u+1)
  | 0 => EmptyTuple.{u}
  | n+1 => C × Tuple C n

instance tupleCategory (C : Type (u+1)) [Category.{u} C] : (n : ℕ) → Category.{u} (Tuple C n)
  | 0 => inferInstanceAs (Category.{u} EmptyTuple.{u})
  | n+1 =>
    letI := tupleCategory C n
    inferInstanceAs (Category.{u} (C × Tuple C n))

/-- Tensor the fibers in their tuple order. -/
def tensorFiber (F : C ⥤ ModuleCat.{u} k) : (n : ℕ) → Tuple C n ⥤ ModuleCat.{u} k
  | 0 => emptyFiber k
  | n+1 => exterior F (tensorFiber F n)

variable (F : C ⥤ ModuleCat.{u} k) [∀ X, FiniteDimensional k (F.obj X)]

theorem tensorFiber_finite : ∀ (n : ℕ) (P : Tuple C n), FiniteDimensional k ((tensorFiber F n).obj P)
  | 0, _ => inferInstanceAs (FiniteDimensional k k)
  | n+1, P => by
    let _ := tensorFiber_finite n P.2
    exact inferInstanceAs (FiniteDimensional k (F.obj P.1 ⊗[k] (tensorFiber F n).obj P.2))

attribute [local instance] tensorFiber_finite

variable [HasCoend (bifunctor F)]

theorem tensorFiber_hasCoend : (n : ℕ) → HasCoend (bifunctor (tensorFiber F n))
  | 0 => emptyHasCoend k
  | n+1 =>
    letI := tensorFiber_hasCoend n
    exteriorHasCoend F (tensorFiber F n)

attribute [local instance] tensorFiber_hasCoend

/-- Coend Fubini in every degree, with coefficients identified by `b`. -/
def tensorFiberEquiv {H : ModuleCat.{u} k} (b : Coend F ≃ₗ[k] H) :
    (n : ℕ) → Coend (tensorFiber F n) ≃ₗ[k] tensorPowerObject (C := ModuleCat k) H n
  | 0 => emptyCoendEquiv k
  | n+1 =>
    letI : HasCoend (bifunctor (exterior F (tensorFiber F n))) := exteriorHasCoend F (tensorFiber F n)
    exteriorCoendEquiv F (tensorFiber F n) ≪≫ₗ TensorProduct.congr b (tensorFiberEquiv b n)

/-- The full dual of the tensor power parametrizes the natural endomorphisms. -/
def cochainsEquiv {H : ModuleCat.{u} k} (b : Coend F ≃ₗ[k] H) (n : ℕ) :
    End (tensorFiber F n) ≃ₗ[k] Dual k (tensorPowerObject (C := ModuleCat k) H n) :=
  endEquivDual (tensorFiber F n) ≪≫ₗ (tensorFiberEquiv F b n).symm.dualMap

end CatLib.MatrixCoefficient

namespace CatLib.FiniteRightComodule
open CategoryTheory Limits MonoidalCategory MatrixCoefficient Module

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

/-- The degreewise identification in EGNO 7.22.3, as corrected.
The Hopf antipode is unnecessary for the cochain spaces. -/
def cochainsEquiv (n : ℕ) : End (tensorFiber (forget k H) n) ≃ₗ[k]
    Dual k (tensorPowerObject (C := ModuleCat k) (ModuleCat.of k H) n) :=
  letI : HasCoend (bifunctor (forget k H)) := RingFiberPair.coendExists (RingFiberPair.comodules (BialgCat.of k H))
  MatrixCoefficient.cochainsEquiv (forget k H) (H := ModuleCat.of k H)
    (coendEquiv k H).toLinearEquiv n

end CatLib.FiniteRightComodule
