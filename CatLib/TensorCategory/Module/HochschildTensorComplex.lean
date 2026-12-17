/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:32:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildTensorBoundary
public import CatLib.TensorCategory.Module.HochschildDegree
public import CatLib.CategoryTheory.Homological.ModuleTransport

/-! # The complex of natural endomorphisms of tensor powers, with the usual faces

All objects, maps and coefficients in the complex come from the category C.
The hypotheses on the explicit alternating sum are propositions, so the
construction is independent of how they are verified.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory Limits Words
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Words.tupleCategory FiniteMultitensorCategory.reverseTensor
universe u v l
variable (k : Type l) [Field k] (C : Type u) [Category.{v} C] [FiniteMultitensorCategory k C]

/-- Naturality, linearity and square-zero for the explicit alternating sum (7.78). -/
structure TensorBoundaryLaws : Prop where
  natural (n : ℕ) (f : tensorCochains (C := C) k n) : tensorBoundary n f.val ∈ tensorCochains (C := C) k (n+1)
  additive (n : ℕ) (f g : tensorCochains (C := C) k n) :
    tensorBoundary n (f+g).val = tensorBoundary n f.val + tensorBoundary n g.val
  scalar (n : ℕ) (a : k) (f : tensorCochains (C := C) k n) :
    tensorBoundary n (a • f).val = a • tensorBoundary n f.val
  square (n : ℕ) (f : tensorCochains (C := C) k n) : tensorBoundary (n+1) (tensorBoundary n f.val) = 0

/-- Ordinary natural endomorphisms of the n-ary tensor functor in C. -/
abbrev tensorTerm (n : ℕ) : ModuleCat.{max u v} k :=
  ModuleCat.of k (tensorFunctor C n ⟶ tensorFunctor C n)

/-- Coordinates in the equivalent tuple category labelled by dual objects. -/
def tensorCoordinates (n : ℕ) : tensorTerm k C n ≃ₗ[k] tensorCochains (C := C) k n :=
  (reindexTensor k n).trans (wordEndEquiv k n).symm

variable (L : TensorBoundaryLaws k C)

/-- The alternating sum restricted to natural tensor cochains. -/
def tensorBoundaryLinear (n : ℕ) : tensorCochains (C := C) k n →ₗ[k] tensorCochains (C := C) k (n+1) where
  toFun f := ⟨tensorBoundary n f.val,L.natural n f⟩
  map_add' f g := Subtype.ext (L.additive n f g)
  map_smul' a f := Subtype.ext (L.scalar n a f)

/-- The usual differential on endomorphisms of tensor functors. -/
def tensorDifferential (n : ℕ) : tensorTerm k C n ⟶ tensorTerm k C (n+1) :=
  ModuleCat.ofHom <| (tensorCoordinates k C (n+1)).symm.toLinearMap ∘ₗ tensorBoundaryLinear k C L n ∘ₗ
    (tensorCoordinates k C n).toLinearMap

/-- The component formula of the differential, with the variables reindexed by duality. -/
theorem tensorDifferential_apply (n : ℕ) (f : tensorTerm k C n) :
    (tensorCoordinates k C (n+1) (tensorDifferential k C L n f)).val =
      tensorBoundary n (tensorCoordinates k C n f).val := by
  change ((tensorCoordinates k C (n+1)) ((tensorCoordinates k C (n+1)).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem tensorDifferential_sq (n : ℕ) :
    tensorDifferential k C L n ≫ tensorDifferential k C L (n+1) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (tensorCoordinates k C (n+2)).injective
  apply Subtype.ext
  change ((tensorCoordinates k C (n+2)) (tensorDifferential k C L (n+1) (tensorDifferential k C L n x))).val =
    ((tensorCoordinates k C (n+2)) 0).val
  rw [tensorDifferential_apply,tensorDifferential_apply,map_zero,L.square]
  rfl

/-- The Davydov–Yetter complex with unit coefficients. Its terms are the actual
endomorphisms of tensor functors, and its maps are the categorical alternating sums. -/
def tensorComplex : CochainComplex (ModuleCat.{max u v} k) ℕ :=
  CochainComplex.of (tensorTerm k C) (tensorDifferential k C L) (tensorDifferential_sq k C L)

end CatLib.InternalHochschild
