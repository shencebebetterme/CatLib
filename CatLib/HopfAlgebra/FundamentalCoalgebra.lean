/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:28:19 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteSubcoalgebra
public import CatLib.TensorCategory.CoendReconstruction.CoalgebraEquiv

/-! # The fundamental theorem of coalgebras

The coefficient coalgebra of each finite comodule is finite-dimensional.
Recovering a coalgebra from its forgetful functor expresses every element
as such a coefficient, even over an arbitrary field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MatrixCoefficient
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

namespace FiniteRightComodule
local notation "U" => FiniteRightComodule.forget k A

variable [HasCoend (bifunctor (FiniteRightComodule.forget k A))]
variable (X : FiniteRightComodule k A)

/-- The map from the matrix coalgebra of a fiber into the original coalgebra. -/
def matrixMap : Module.Dual k ((U).obj X) ⊗[k] (U).obj X →ₗ[k] A :=
  recoverCoeff k A ∘ₗ (coend.ι (bifunctor U) X).hom

theorem matrixMap_tmul (φ : Module.Dual k ((U).obj X)) (x : (U).obj X) :
    matrixMap X (φ ⊗ₜ[k] x) = recoverCoeff k A (coeff U X φ x) := rfl

theorem matrixMap_isSubcoalgebra : IsSubcoalgebra (LinearMap.range (matrixMap X)) := by
  let S := LinearMap.range (matrixMap X)
  have mem (φ : Module.Dual k ((U).obj X)) (x : (U).obj X) :
      recoverCoeff k A (coeff U X φ x) ∈ S := ⟨φ ⊗ₜ[k] x, rfl⟩
  rintro a ⟨z,rfl⟩
  induction z with
  | add z w hz hw => rw [map_add, map_add]; exact Submodule.add_mem _ hz hw
  | tmul φ x =>
    rw [matrixMap_tmul, ← recoverCoeff_comul]
    change TensorProduct.map (recoverCoeff k A) (recoverCoeff k A)
      (MatrixCoefficient.comul U (coeff U X φ x)) ∈ _
    rw [comul_coeff, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [TensorProduct.map_tmul]
    let b := Module.finBasis k ((U).obj X)
    exact ⟨(⟨_,mem φ (b i)⟩ : S) ⊗ₜ[k] (⟨_,mem (b.coord i) x⟩ : S), rfl⟩

/-- The finite coefficient coalgebra of X. -/
def matrixCoalgebra : FiniteSubcoalgebra k A :=
  ⟨LinearMap.range (matrixMap X), matrixMap_isSubcoalgebra X, by infer_instance⟩

end FiniteRightComodule

namespace FiniteSubcoalgebra
open FiniteRightComodule

variable (k) in
/-- Every coalgebra element lies in a finite-dimensional subcoalgebra. -/
theorem exists_mem (a : A) : ∃ S : FiniteSubcoalgebra k A, a ∈ S.val := by
  let := hasCoend (FiniteRightComodule.forget k A)
  obtain ⟨z,rfl⟩ := recoverCoeff_surjective k A a
  obtain ⟨X,φ,x,rfl⟩ := exists_coeff (FiniteRightComodule.forget k A) z
  exact ⟨matrixCoalgebra X, φ ⊗ₜ[k] x, rfl⟩

/-- Every finite-dimensional subspace is contained in a finite-dimensional subcoalgebra. -/
theorem exists_le (U : Submodule k A) [FiniteDimensional k U] :
    ∃ S : FiniteSubcoalgebra k A, U ≤ S.val := by
  let b := Module.finBasis k U
  choose S hS using fun i => exists_mem k (b i : A)
  refine ⟨Finset.univ.sup S, ?_⟩
  intro x hx
  let u : U := ⟨x, hx⟩
  have eq : ∑ i, b.repr u i • (b i : A) = x := by
    have h := congrArg U.subtype (b.sum_repr u)
    rw [map_sum] at h
    simpa only [map_smul, Submodule.subtype_apply] using h
  rw [← eq]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have le : S i ≤ Finset.univ.sup S := Finset.le_sup (f := S) (Finset.mem_univ i)
  exact le (hS i)

end FiniteSubcoalgebra
end CatLib
