/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:11:37 +08:00
-/
module

public import CatLib.LieTheory.EnvelopingAlgebra.FilteredPBW
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Enveloping algebras of complementary subalgebras

In Kirillov 5.14 the two subalgebras need not commute. Put the first
basis before the second in the PBW order. Multiplication identifies the
tensor-product basis with the ambient basis, giving a linear equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory
open UniversalEnvelopingAlgebra Module
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (A B : LieSubalgebra K L)
local notation "U" => UniversalEnvelopingAlgebra K

/-- Inclusion of a Lie subalgebra induces an algebra homomorphism on enveloping algebras. -/
def envelopingInclusion : U A →ₐ[K] U L := lift K ((ι K).comp A.incl)

@[simp] theorem envelopingInclusion_ι (x : A) :
    envelopingInclusion A (ι K x) = ι K (x : L) := lift_ι_apply K _ x

/-- Multiply the two images in the indicated order. -/
def envelopingProductMap : U A ⊗[K] U B →ₗ[K] U L :=
  TensorProduct.lift ((LinearMap.mul K (U L)).compl₁₂
    (envelopingInclusion A).toLinearMap (envelopingInclusion B).toLinearMap)

@[simp] theorem envelopingProductMap_tmul (x : U A) (y : U B) :
    envelopingProductMap A B (x ⊗ₜ[K] y) =
      envelopingInclusion A x * envelopingInclusion B y := rfl

variable (h : IsCompl A.toSubmodule B.toSubmodule)

private def combinedBasis {m n : ℕ} (b : Basis (Fin m) K A) (c : Basis (Fin n) K B)
    (hc : IsCompl A.toSubmodule B.toSubmodule) : Basis (Fin (m + n)) K L :=
  ((b.prod c).map (Submodule.prodEquivOfIsCompl _ _ hc)).reindex finSumFinEquiv

include h in
/-- Kirillov 5.14. The ordered multiplication map is bijective when
the subalgebras are complementary as vector spaces. -/
theorem envelopingProductMap_bijective [FiniteDimensional K L] :
    Function.Bijective (envelopingProductMap A B) := by
  let m := finrank K A
  let n := finrank K B
  let b : Basis (Fin m) K A := finBasis K A
  let c : Basis (Fin n) K B := finBasis K B
  let d := combinedBasis A B b c h
  have left (i : Fin m) : d (Fin.castAdd n i) = (b i : L) := by
    simp [d, combinedBasis]
    exact add_zero _
  have right (i : Fin n) : d (Fin.natAdd m i) = (c i : L) := by
    simp [d, combinedBasis]
    exact zero_add _
  let source := (envelopingBasis b).tensorProduct (envelopingBasis c)
  let e := source.equiv (envelopingBasis d) (Fin.appendEquiv m n)
  have he : envelopingProductMap A B = e.toLinearMap := by
    apply source.ext
    rintro ⟨a, z⟩
    rw [LinearEquiv.coe_coe, Basis.equiv_apply]
    dsimp only [source]
    rw [Basis.tensorProduct_apply, envelopingProductMap_tmul,
      envelopingBasis_apply, envelopingBasis_apply, envelopingBasis_apply]
    change _ = envelopingMonomial K L d (Fin.append a z)
    simp only [envelopingMonomial, map_list_prod, List.map_ofFn, Function.comp_def,
      map_pow, envelopingInclusion_ι]
    conv_rhs => rw [List.ofFn_add, List.prod_append]
    congr 2
    · apply congrArg List.ofFn
      funext i
      change _ = ι K (d (Fin.castAdd n i)) ^ Fin.append a z (Fin.castAdd n i)
      rw [left, Fin.append_left]
    · apply congrArg List.ofFn
      funext j
      rw [right, Fin.append_right]
  rw [he]
  exact e.bijective

/-- The PBW factorization, with the original multiplication map as forward map. -/
def envelopingFactorization [FiniteDimensional K L]
    (hc : IsCompl A.toSubmodule B.toSubmodule) : U A ⊗[K] U B ≃ₗ[K] U L :=
  LinearEquiv.ofBijective _ (envelopingProductMap_bijective A B hc)

end CatLib.LieTheory
