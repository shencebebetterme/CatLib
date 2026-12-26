/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simple objects and semisimplicity of the category of finite-dimensional representations of an
algebra; the case of a Hopf algebra with a normalised integral, and of an involutory Hopf
algebra.
-/
public import CatLib.HopfAlgebra.Integral
public import CatLib.HopfAlgebra.FDRepPivotal
public import CatLib.HopfAlgebra.Maschke
public import CatLib.TensorCategory.Semisimple.Spherical.Laws
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
/-! # Simple objects and semisimplicity in `Hopf.FDRep` -/

namespace Hopf

universe u v

section Simple

open CategoryTheory

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- A subspace of a representation is stable when the action of every element of the algebra
maps it into itself. -/
def IsStable (M : FDRep k A) (W : Submodule k M.V) : Prop :=
  ∀ a : A, ∀ w ∈ W, M.ρ a w ∈ W

/-- The action of the algebra on a stable subspace of a representation. -/
def subRep (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W) :
    A →ₐ[k] Module.End k W where
  toFun a := (M.ρ a).restrict (hW a)
  map_one' := by ext w; simp
  map_mul' a b := by ext w; simp
  map_zero' := by ext w; simp
  map_add' a b := by ext w; simp
  commutes' c := by ext w; simp

/-- A stable subspace of a representation, as a representation. -/
def sub (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W) : FDRep k A where
  V := W
  ρ := subRep M W hW

/-- The inclusion of a stable subspace, as a morphism of representations. -/
def subInclusion (M : FDRep k A) (W : Submodule k M.V) (hW : M.IsStable W) : sub M W hW ⟶ M :=
  ⟨W.subtype, mem_intertwiners fun _ => rfl⟩

/-- A morphism of representations with values in a stable subspace, as a morphism to that
subspace. -/
def subLift {N M : FDRep k A} (f : N ⟶ M) (W : Submodule k M.V) (hW : M.IsStable W)
    (hf : ∀ n, f.1 n ∈ W) : N ⟶ sub M W hW :=
  ⟨f.1.codRestrict W hf, mem_intertwiners fun a =>
    LinearMap.ext fun n => Subtype.ext (f.2.apply a n)⟩

/-- The kernel of a morphism of representations is stable. -/
theorem isStable_ker {M N : FDRep k A} (f : M ⟶ N) : M.IsStable (LinearMap.ker f.1) :=
  fun a w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [f.2.apply a w, hw, map_zero]

/-- The range of a morphism of representations is stable. -/
theorem isStable_range {M N : FDRep k A} (f : M ⟶ N) : N.IsStable (LinearMap.range f.1) := by
  rintro a _ ⟨m, rfl⟩
  exact ⟨M.ρ a m, f.2.apply a m⟩

/-- An isomorphism of representations is bijective. -/
theorem bijective_of_isIso {M N : FDRep k A} (f : M ⟶ N) [IsIso f] : Function.Bijective f.1 := by
  refine Function.bijective_iff_has_inverse.2 ⟨(inv f).1, fun x => ?_, fun y => ?_⟩
  · exact LinearMap.congr_fun (congrArg Subtype.val (IsIso.hom_inv_id f)) x
  · exact LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id f)) y

/-- A bijective morphism of representations is an isomorphism. -/
theorem isIso_of_bijective {M N : FDRep k A} (f : M ⟶ N) (h : Function.Bijective f.1) :
    IsIso f :=
  (isoOfLinearEquiv (LinearEquiv.ofBijective f.1 h) f.2).isIso_hom

/-- The identity of a representation on a non-zero space is not zero. -/
theorem id_ne_zero (M : FDRep k A) [Nontrivial M.V] : 𝟙 M ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : M.V)
  exact hx (LinearMap.congr_fun (congrArg Subtype.val h) x)

section Regular

variable {X : Type*} [AddCommGroup X] [Module k X] [Module.Finite k X]

/-- A representation of `A` on a finite-dimensional space `X` in any universe, as an object of
the category of representations: the action is transported to the space of coordinate vectors
for a basis of `X`. -/
noncomputable def ofRep (σ : A →ₐ[k] Module.End k X) : FDRep k A where
  V := Fin (Module.finrank k X) → k
  ρ := ((Module.finBasis k X).equivFun.conjAlgEquiv k).toAlgHom.comp σ

/-- The coordinates that identify a finite-dimensional space carrying a representation with the
space of the object `Hopf.FDRep.ofRep`. -/
noncomputable def ofRepEquiv (σ : A →ₐ[k] Module.End k X) : X ≃ₗ[k] (ofRep σ).V :=
  (Module.finBasis k X).equivFun

/-- The coordinates commute with the actions. -/
theorem ofRep_ρ_apply (σ : A →ₐ[k] Module.End k X) (a : A) (x : X) :
    (ofRep σ).ρ a (ofRepEquiv σ x) = ofRepEquiv σ (σ a x) := by
  change ofRepEquiv σ (σ a ((ofRepEquiv σ).symm (ofRepEquiv σ x))) = _
  rw [LinearEquiv.symm_apply_apply]

variable (k A) in
/-- The regular representation of a finite-dimensional algebra: the algebra acting on itself by
left multiplication, in coordinates for a basis. -/
noncomputable def regular [Module.Finite k A] : FDRep k A :=
  ofRep (Algebra.lmul k A)

variable (k A) in
/-- The coordinates that identify a finite-dimensional algebra with the space of its regular
representation. -/
noncomputable def regularEquiv [Module.Finite k A] : A ≃ₗ[k] (regular k A).V :=
  ofRepEquiv (Algebra.lmul k A)

/-- In the regular representation `a` acts as left multiplication by `a`. -/
theorem regular_ρ_apply [Module.Finite k A] (a b : A) :
    (regular k A).ρ a (regularEquiv k A b) = regularEquiv k A (a * b) :=
  ofRep_ρ_apply (Algebra.lmul k A) a b

/-- A morphism from the regular representation to `M` is determined by the image of the unit of
the algebra, which can be any vector of `M`. -/
noncomputable def homRegularEquiv [Module.Finite k A] (M : FDRep k A) :
    (regular k A ⟶ M) ≃ₗ[k] M.V where
  toFun f := f.1 (regularEquiv k A 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨(LinearMap.applyₗ m ∘ₗ M.ρ.toLinearMap) ∘ₗ (regularEquiv k A).symm.toLinearMap,
    mem_intertwiners fun a => LinearMap.ext fun x => by
      obtain ⟨b, rfl⟩ := (regularEquiv k A).surjective x
      simp [regular_ρ_apply]⟩
  left_inv f := hom_ext (LinearMap.ext fun x => by
    obtain ⟨b, rfl⟩ := (regularEquiv k A).surjective x
    have h := f.2.apply b (regularEquiv k A 1)
    rw [regular_ρ_apply, mul_one] at h
    simp [h])
  right_inv m := by simp

end Regular

end FDRep

end Simple

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra
open scoped Coalgebra

end Hopf
