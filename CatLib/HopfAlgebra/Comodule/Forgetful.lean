/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The monoidal forgetful functor on finite-dimensional comodules and their symmetry.
-/
public import CatLib.HopfAlgebra.Comodule.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section
/-! # The forgetful functor and the symmetry of finite-dimensional comodules -/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

noncomputable section

namespace FDComod

section Forget

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The **forgetful functor** to vector spaces: the underlying space of a finite-dimensional
comodule and the underlying linear map of a map of comodules.

See more: standard notion (Deligne–Milne, Tannakian categories, 2.11) -/
@[simps obj]
def forgetModule : FDComod k A ⥤ ModuleCat.{u} k where
  obj M := ModuleCat.of k M
  map f := ModuleCat.ofHom (Hom.toLinearMap f)

end Forget

section Monoidal

open TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- The forgetful functor is monoidal, by identities. -/
instance monoidalForgetModule : (forgetModule (k := k) (A := A)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left _ _ := rfl, μIso_hom_natural_right _ _ := rfl
      associativity := fun _ _ _ => ModuleCat.hom_ext (ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => ModuleCat.hom_ext (ext' fun _ _ => rfl)
      right_unitality := fun _ => ModuleCat.hom_ext (ext' fun _ _ => rfl) }

end Monoidal

section Flip

variable {k : Type u} {A : Type v} [Field k] [CommSemiring A] [Bialgebra k A]

/-- The exchange of tensor factors commutes with the coactions when `A` is commutative. -/
theorem flip_coact (M N : FDComod k A) :
    (tensorObj N M).coact ∘ₗ (TensorProduct.comm k M N).toLinearMap =
      (TensorProduct.comm k M N).toLinearMap.rTensor A ∘ₗ (tensorObj M N).coact := by
  refine TensorProduct.ext' fun m n => ?_
  change mulTensor k N M A (N.coact n ⊗ₜ[k] M.coact m) =
    (TensorProduct.comm k M N).toLinearMap.rTensor A
      (mulTensor k M N A (M.coact m ⊗ₜ[k] N.coact n))
  generalize M.coact m = s
  generalize N.coact n = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x a =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y b => simp [mul_comm]
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hy']
  | add x x' hx hx' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hx']

/-- The exchange of the factors of a tensor product of comodules over a commutative bialgebra. -/
def flip (M N : FDComod k A) : M ⊗ N ⟶ N ⊗ M :=
  ofHom (M := tensorObj M N) (N := tensorObj N M) (TensorProduct.comm k M N).toLinearMap
    (flip_coact M N)

end Flip

end FDComod
