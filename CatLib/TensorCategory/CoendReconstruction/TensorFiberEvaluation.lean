/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:15:57 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.TensorFibers

/-! # Evaluating a cochain on pure vectors and covectors

A matrix entry of a natural endomorphism is the value of the corresponding
functional on a tensor of matrix coefficients. This also fixes the order
of the arguments in the Hochschild differential.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory MonoidalCategory Limits Module TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] (F : C ⥤ ModuleCat.{u} k)

/-- A vector and covector in a common fiber. -/
structure Entry where
  obj : C
  covector : Dual k (F.obj obj)
  vector : F.obj obj

/-- The objects underlying a list of matrix entries. -/
def entryTuple : (n : ℕ) → (Fin n → Entry F) → Tuple C n
  | 0, _ => ⟨⟨PUnit.unit⟩⟩
  | n+1, w => ((w 0).obj, entryTuple n (w ∘ Fin.succ))

/-- A decomposable vector in the tensor fiber. -/
def entryVector : (n : ℕ) → (w : Fin n → Entry F) → (tensorFiber F n).obj (entryTuple F n w)
  | 0, _ => (1 : k)
  | n+1, w => (w 0).vector ⊗ₜ[k] entryVector n (w ∘ Fin.succ)

/-- A pure tensor in the right-associated tensor power, with trailing unit. -/
def purePower (V : ModuleCat.{u} k) : (n : ℕ) → (Fin n → V) →
    tensorPowerObject (C := ModuleCat k) V n
  | 0, _ => (1 : k)
  | n+1, w => w 0 ⊗ₜ[k] purePower V n (w ∘ Fin.succ)

variable [∀ X, FiniteDimensional k (F.obj X)]
attribute [local instance] tensorFiber_finite

/-- The dual tensor obtained by multiplying the component covectors. -/
def entryCovector : (n : ℕ) → (w : Fin n → Entry F) →
    Dual k ((tensorFiber F n).obj (entryTuple F n w))
  | 0, _ => (LinearMap.id : Dual k k)
  | n+1, w => dualDistribEquiv k (F.obj (w 0).obj)
      ((tensorFiber F n).obj (entryTuple F n (w ∘ Fin.succ)))
      ((w 0).covector ⊗ₜ[k] entryCovector n (w ∘ Fin.succ))

variable [HasCoend (bifunctor F)] {H : ModuleCat.{u} k} (b : Coend F ≃ₗ[k] H)
attribute [local instance] tensorFiber_hasCoend

/-- The scalar coefficient in a single fiber, viewed in a model of the coend. -/
def entryCoefficient (a : Entry F) : H := b (coeff F a.obj a.covector a.vector)

theorem tensorFiberEquiv_coeff (n : ℕ) (w : Fin n → Entry F) :
    tensorFiberEquiv F b n (coeff _ (entryTuple F n w) (entryCovector F n w) (entryVector F n w)) =
      purePower H n (entryCoefficient F b ∘ w) := by
  induction n with
  | zero => exact emptyCoendEquiv_coeff k _ LinearMap.id 1
  | succ n ih =>
    let G := tensorFiber F n
    let P := entryTuple F n (w ∘ Fin.succ)
    let : HasCoend (bifunctor (exterior F G)) := exteriorHasCoend F G
    change TensorProduct.congr b (tensorFiberEquiv F b n) (exteriorCoendEquiv F G
      (coeff (exterior F G) ((w 0).obj, P)
        (dualDistribEquiv k (F.obj (w 0).obj) (G.obj P)
          ((w 0).covector ⊗ₜ[k] entryCovector F n (w ∘ Fin.succ)))
        ((w 0).vector ⊗ₜ[k] entryVector F n (w ∘ Fin.succ)))) = _
    rw [exteriorCoendEquiv_coeff F G, TensorProduct.congr_tmul]
    dsimp only [G, P]
    rw [ih]
    rfl

/-- Evaluation on decomposable entries identifies a cochain with its
functional on the tensor power. -/
theorem cochainsEquiv_apply (n : ℕ) (t : End (tensorFiber F n)) (w : Fin n → Entry F) :
    cochainsEquiv F b n t (purePower H n (entryCoefficient F b ∘ w)) =
      entryCovector F n w ((t.asHom.app (entryTuple F n w)).hom (entryVector F n w)) := by
  rw [← tensorFiberEquiv_coeff F b]
  change evaluate (tensorFiber F n) t ((tensorFiberEquiv F b n).symm ((tensorFiberEquiv F b n) _)) = _
  rw [LinearEquiv.symm_apply_apply, evaluate_coeff]

end CatLib.MatrixCoefficient
