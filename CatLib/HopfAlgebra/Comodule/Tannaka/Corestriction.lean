/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Corestriction of comodules along maps of coalgebras and of bialgebras.
-/
public import CatLib.HopfAlgebra.Comodule.Monoidal
public import CatLib.HopfAlgebra.Comodule.Exact
public import CatLib.HopfAlgebra.Comodule.FunctionalAction
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Coalgebra.Hom

@[expose] public section
/-! # Corestriction of comodules -/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v w

noncomputable section

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [AddCommMonoid A] [Module k A]
  [Coalgebra k A] [AddCommMonoid B] [Module k B] [Coalgebra k B]

/-- A comodule over `A` as a comodule over `B`, along a map of coalgebras. -/
abbrev corestrictObj (f : A →ₗc[k] B) (M : FDComod k A) : FDComod k B where
  carrier := M
  coact := f.toLinearMap.lTensor M ∘ₗ M.coact
  coassoc := by
    have h1 : (f.toLinearMap.lTensor M ∘ₗ M.coact).rTensor B ∘ₗ f.toLinearMap.lTensor M =
        (f.toLinearMap.lTensor M).rTensor B ∘ₗ f.toLinearMap.lTensor (M ⊗[k] A) ∘ₗ
          M.coact.rTensor A := by
      apply TensorProduct.ext'
      intro m a
      simp
    have h2 : (TensorProduct.assoc k M B B).toLinearMap ∘ₗ (f.toLinearMap.lTensor M).rTensor B ∘ₗ
          f.toLinearMap.lTensor (M ⊗[k] A) =
        (TensorProduct.map f.toLinearMap f.toLinearMap).lTensor M ∘ₗ
          (TensorProduct.assoc k M A A).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro m a b
      rfl
    calc (TensorProduct.assoc k M B B).toLinearMap ∘ₗ
          (f.toLinearMap.lTensor M ∘ₗ M.coact).rTensor B ∘ₗ f.toLinearMap.lTensor M ∘ₗ M.coact
        = ((TensorProduct.assoc k M B B).toLinearMap ∘ₗ (f.toLinearMap.lTensor M).rTensor B ∘ₗ
            f.toLinearMap.lTensor (M ⊗[k] A)) ∘ₗ M.coact.rTensor A ∘ₗ M.coact := by
          rw [← LinearMap.comp_assoc M.coact (f.toLinearMap.lTensor M), h1]
          rfl
      _ = (TensorProduct.map f.toLinearMap f.toLinearMap).lTensor M ∘ₗ
            ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
          rw [h2]
          rfl
      _ = (Coalgebra.comul (R := k) (A := B)).lTensor M ∘ₗ f.toLinearMap.lTensor M ∘ₗ M.coact := by
          rw [M.coassoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
            ← LinearMap.lTensor_comp, f.map_comp_comul]
  counit := by
    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp, f.counit_comp, M.counit]

/-- Corestriction along a map of coalgebras, on finite-dimensional comodules. -/
def corestrict (f : A →ₗc[k] B) : FDComod k A ⥤ FDComod k B where
  obj M := corestrictObj f M
  map {M N} g := ofHom (M := corestrictObj f M) (N := corestrictObj f N)
    (Hom.toLinearMap (M := M) (N := N) g) <| by
    change (f.toLinearMap.lTensor N ∘ₗ N.coact) ∘ₗ Hom.toLinearMap g =
      (Hom.toLinearMap g).rTensor B ∘ₗ f.toLinearMap.lTensor M ∘ₗ M.coact
    rw [LinearMap.comp_assoc, Hom.comm g, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- A functional on the target acts on a corestricted comodule through its composition with the
map of coalgebras. -/
theorem act_corestrictObj (f : A →ₗc[k] B) (ψ : B →ₗ[k] k) (M : FDComod k A) :
    act ψ (corestrictObj f M) = act (ψ ∘ₗ f.toLinearMap) M := by
  rw [act, act, LinearMap.lTensor_comp]
  rfl

end Coalgebra

end FDComod
