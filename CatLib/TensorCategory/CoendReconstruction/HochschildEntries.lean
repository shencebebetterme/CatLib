/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:19:45 +08:00
-/
module

public import CatLib.TensorCategory.CoendReconstruction.TensorFiberEvaluation

/-! # The counit and product on matrix entries of comodules

Tensoring adjacent comodules multiplies their coefficients in the given
order. In either outside position, evaluation of the identity is the
counit. These are precisely the three kinds of Hochschild faces.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k]

/-- Linear maps out of a tensor power are determined by decomposable tensors. -/
theorem purePower_ext (V : ModuleCat.{u} k) {R : Type u} [AddCommGroup R] [Module k R]
    (n : ℕ) (f g : tensorPowerObject (C := ModuleCat k) V n →ₗ[k] R)
    (h : ∀ w : Fin n → V, f (purePower V n w) = g (purePower V n w)) : f = g := by
  induction n with
  | zero => exact LinearMap.ext_ring (h Fin.elim0)
  | succ n ih =>
    apply TensorProduct.ext'
    intro a z
    let l := TensorProduct.mk k V (tensorPowerObject (C := ModuleCat k) V n) a
    have e := ih (f.comp l) (g.comp l) (fun v => by
      change f (a ⊗ₜ[k] purePower V n v) = g (a ⊗ₜ[k] purePower V n v)
      simpa only [purePower, Fin.cons_zero, Fin.cons_succ, Function.comp_def] using h (Fin.cons a v))
    exact LinearMap.congr_fun e z

end CatLib.MatrixCoefficient

namespace CatLib.FiniteRightComodule
open CategoryTheory MonoidalCategory Limits MatrixCoefficient Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]
local notation "U" => forget k H
local notation "EntryH" => MatrixCoefficient.Entry (forget k H)
local instance : HasCoend (bifunctor (forget k H)) :=
  RingFiberPair.coendExists (RingFiberPair.comodules (BialgCat.of k H))

/-- The vector coefficient, as an element of the given bialgebra. -/
def coefficientOfEntry (a : EntryH) : H :=
  (coendEquiv k H) (coeff (U) a.obj a.covector a.vector)

theorem counit_coefficientOfEntry (a : EntryH) :
    (Bialgebra.counitAlgHom k H) (coefficientOfEntry k H a) = a.covector a.vector :=
  (recoverCoeff_counit k H _).trans (counit_coeff (U) _ _ _)

/-- The entry obtained by tensoring an adjacent pair of arguments. -/
def tensorEntry (a b : EntryH) : EntryH where
  obj := a.obj ⊗ b.obj
  covector := tensorForm (U) a.obj b.obj a.covector b.covector
  vector := (Functor.LaxMonoidal.μ (U) a.obj b.obj).hom (a.vector ⊗ₜ[k] b.vector)

theorem coefficientOfEntry_tensor (a b : EntryH) :
    coefficientOfEntry k H (tensorEntry k H a b) = coefficientOfEntry k H a * coefficientOfEntry k H b := by
  change recoverCoeff k H (coeff (U) _ (tensorForm (U) _ _ _ _) _) =
    recoverCoeff k H _ * recoverCoeff k H _
  dsimp only [tensorEntry]
  rw [← coeff_mul_coeff, recoverCoeff_mul]

theorem coefficientOfEntry_surjective : Function.Surjective (coefficientOfEntry k H) := by
  intro z
  obtain ⟨w, rfl⟩ := (coendEquiv k H).surjective z
  obtain ⟨X, φ, x, rfl⟩ := exists_coeff (U) w
  exact ⟨⟨X, φ, x⟩, rfl⟩

/-- A cochain evaluated on a word of matrix entries. -/
theorem cochainsEquiv_matrix (n : ℕ) (t : End (tensorFiber (U) n)) (w : Fin n → EntryH) :
    cochainsEquiv k H n t (purePower (ModuleCat.of k H) n (coefficientOfEntry k H ∘ w)) =
      entryCovector (U) n w ((t.asHom.app (entryTuple (U) n w)).hom (entryVector (U) n w)) :=
  cochainsEquiv_apply (U) (H := ModuleCat.of k H) (coendEquiv k H).toLinearEquiv n t w

/-- Equality on the entries in the Hochschild face calculation detects equality of cochains. -/
theorem cochain_ext (n : ℕ) (s t : End (tensorFiber (U) n))
    (h : ∀ w : Fin n → EntryH, entryCovector (U) n w
      ((s.asHom.app (entryTuple (U) n w)).hom (entryVector (U) n w)) =
      entryCovector (U) n w ((t.asHom.app (entryTuple (U) n w)).hom (entryVector (U) n w))) : s = t := by
  apply (cochainsEquiv k H n).injective
  apply purePower_ext (ModuleCat.of k H)
  intro v
  choose w hw using fun j => coefficientOfEntry_surjective k H (v j)
  rw [show v = coefficientOfEntry k H ∘ w from (funext hw).symm,
    cochainsEquiv_matrix, cochainsEquiv_matrix, h]

end CatLib.FiniteRightComodule
