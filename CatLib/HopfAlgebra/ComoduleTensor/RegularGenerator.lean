/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:27:53 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Basic
public import CatLib.HopfAlgebra.FiniteCoend

/-! # The regular generator of a finite coalgebra's comodule category

A vector generating a free rank-one module over the convolution dual
represents the forgetful functor by evaluation. We keep the vector explicit
so we can recognize the tensor of two such generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Limits WithConv
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
variable {P : FiniteRightComodule k A}

/-- The orbit map identifies P with the regular module of the dual algebra. -/
def IsRegularGenerator (x : P.obj) : Prop :=
  Function.Bijective (LinearMap.toSpanSingleton (WithConv (A →ₗ[k] k)) P.obj x)

namespace IsRegularGenerator
variable {x : P.obj} (h : IsRegularGenerator (P := P) x)

include h

/-- Giving a comodule map out of the regular object amounts to choosing one vector. -/
def evalEquiv (X : FiniteRightComodule k A) : (P ⟶ X) ≃ₗ[k] X.obj := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (WithConv (A →ₗ[k] k)) P.obj x) h
  let L : (P ⟶ X) →ₗ[k] X.obj :=
    { toFun := fun f => linear f x
      map_add' := fun f g => rfl
      map_smul' := fun a f => rfl }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro f g eq
    change f.hom.hom x = g.hom.hom x at eq
    apply hom_ext
    intro z
    obtain ⟨a,rfl⟩ := h.surjective z
    change f.hom.hom (a • x) = g.hom.hom (a • x)
    rw [map_smul, map_smul, eq]
  · intro y
    refine ⟨ObjectProperty.homMk (ModuleCat.ofHom
      ((LinearMap.toSpanSingleton (WithConv (A →ₗ[k] k)) X.obj y).comp e.symm.toLinearMap)), ?_⟩
    change e.symm x • y = y
    have hx : e 1 = x := one_smul _ _
    rw [show e.symm x = 1 from e.symm_apply_eq.mpr hx.symm, one_smul]

@[simp] theorem evalEquiv_apply {X : FiniteRightComodule k A} (f : P ⟶ X) : h.evalEquiv X f = linear f x := rfl

/-- Projectivity follows by lifting the image of the generator. -/
theorem projective : Projective P := by
  constructor
  intro X Y f p ep
  have := (forget k A).map_epi p
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective _).mp this (linear f x)
  obtain ⟨g,hg⟩ := (h.evalEquiv X).surjective z
  refine ⟨g, (h.evalEquiv Y).injective ?_⟩
  change linear p (h.evalEquiv X g) = linear f x
  rw [hg]
  exact hz

/-- The regular object detects all arrows. -/
theorem isSeparator : IsSeparator P := by
  rw [Preadditive.isSeparator_iff]
  intro X Y f eq
  apply hom_ext
  intro z
  obtain ⟨a,rfl⟩ := (h.evalEquiv X).surjective z
  exact congrArg (fun b : P ⟶ Y => linear b x) (eq a)

end IsRegularGenerator

variable (k A) [FiniteDimensional k A]

/-- The dual algebra with its left regular action, as a right A-comodule. -/
def dualRegular : FiniteRightComodule k A := by
  let R := WithConv (A →ₗ[k] k)
  exact (dualEquivalence k A).inverse.obj (FGModuleCat.of R R)

/-- The unit of the dual algebra generates the regular comodule. -/
theorem dualRegular_one : IsRegularGenerator (P := dualRegular k A) (1 : WithConv (A →ₗ[k] k)) := by
  change Function.Bijective (fun a : WithConv (A →ₗ[k] k) => a * 1)
  simp only [mul_one]
  exact Function.bijective_id

end CatLib.FiniteRightComodule
