/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:58:41 +08:00
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Scalar descent with prescribed bases

A comparison identifies a basis of a smaller module with a basis over
the larger field. The same holds after tensoring comparisons. A linear map
whose values on the specified basis lie in the smaller space lifts uniquely.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module
open scoped TensorProduct
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W]
    {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module K X] [Module K Y] [Module K Z]
    [Module k X] [Module k Y] [Module k Z]
    [IsScalarTower k K X] [IsScalarTower k K Y] [IsScalarTower k K Z]
    {ι κ : Type*}

/-- A scalar restriction model of a vector space with the same basis labels. -/
structure BasisModel (k K ι U X : Type*) [CommRing k] [Field K] [Algebra k K]
    [AddCommGroup U] [Module k U] [AddCommGroup X] [Module K X] [Module k X] where
  source : Basis ι k U
  target : Basis ι K X
  incl : U →ₗ[k] X
  basis_eq (i : ι) : incl (source i) = target i

namespace BasisModel
variable (m : BasisModel k K ι U X) (n : BasisModel k K κ V Y)

theorem injective [IsDomain k] [IsTorsionFree k K] : Function.Injective m.incl := by
  apply LinearMap.injective_of_linearIndependent m.source.span_eq
  simpa only [Function.comp_def,m.basis_eq] using m.target.linearIndependent.restrict_scalars' k

omit [IsScalarTower k K X] in
theorem range_eq : LinearMap.range m.incl = Submodule.span k (Set.range m.target) := by
  rw [← Submodule.map_top,← m.source.span_eq,Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,m.basis_eq]

/-- Compare tensor products using the given coefficient ring and larger field, respectively. -/
def tensor : BasisModel k K (ι × κ) (U ⊗[k] V) (X ⊗[K] Y) where
  source := m.source.tensorProduct n.source
  target := m.target.tensorProduct n.target
  incl := TensorProduct.lift (((TensorProduct.mk K X Y).restrictScalars₁₂ k k).compl₁₂ m.incl n.incl)
  basis_eq := fun ⟨i,j⟩ => by simp only [Basis.tensorProduct_apply,TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply,LinearMap.restrictScalars₁₂_apply_apply,m.basis_eq,n.basis_eq,TensorProduct.mk_apply]

@[simp] theorem tensor_incl_tmul (u : U) (v : V) :
    (m.tensor n).incl (u ⊗ₜ[k] v) = m.incl u ⊗ₜ[K] n.incl v := rfl

/-- Lift a field-linear map that carries basis vectors to the small form. -/
def descend (f : X →ₗ[K] Y) (h : ∀ i, f (m.target i) ∈ LinearMap.range n.incl) : U →ₗ[k] V :=
  m.source.constr k fun i => (h i).choose

theorem incl_descend (f : X →ₗ[K] Y) (h : ∀ i, f (m.target i) ∈ LinearMap.range n.incl) (x : U) :
    n.incl (m.descend n f h x) = f (m.incl x) := by
  suffices e : n.incl ∘ₗ m.descend n f h = f.restrictScalars k ∘ₗ m.incl from LinearMap.congr_fun e x
  apply m.source.ext
  intro i
  simp only [LinearMap.comp_apply,descend,Basis.constr_basis,m.basis_eq,LinearMap.restrictScalars_apply]
  exact (h i).choose_spec

/-- A basis over a larger field induces a model on its span over the coefficient ring. -/
def ofBasis (k : Type*) [CommRing k] [IsDomain k] [Algebra k K] [IsTorsionFree k K]
    [Module k X] [IsScalarTower k K X] (b : Basis ι K X) :
    BasisModel k K ι (Submodule.span k (Set.range b)) X where
  source := b.restrictScalars k
  target := b
  incl := Submodule.subtype _
  basis_eq := b.restrictScalars_apply k

/-- Compare the scalar rings themselves as one-dimensional spaces. -/
def scalar (k K : Type*) [CommRing k] [Field K] [Algebra k K] : BasisModel k K Unit k K where
  source := Basis.singleton Unit k
  target := Basis.singleton Unit K
  incl := Algebra.linearMap k K
  basis_eq i := by simp

end BasisModel
end CatLib.ScalarDescent
