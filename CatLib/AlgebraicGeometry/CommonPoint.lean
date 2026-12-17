/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:24:40 +08:00
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Common points of affine images

Two dominant maps from integral affine varieties to the same affine variety have
intersecting images on geometric points. We use the nonzero tensor product of the
two coordinate rings over their common image and the weak Nullstellensatz.
-/

@[expose] public section

namespace CatLib.Affine

open TensorProduct

variable {k A B C : Type*} [Field k] [IsAlgClosed k]
  [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]

/-- A nonzero finite type algebra over an algebraically closed field has a `k`-point. -/
theorem exists_point (k B : Type*) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [Nontrivial B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  exact ⟨(IsAlgClosed.lift : (B ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

variable [IsDomain B] [IsDomain C] [Algebra.FiniteType k B] [Algebra.FiniteType k C]

/-- Dominant maps `Spec B → Spec A ← Spec C` from integral affine varieties
over `k` admit a pair of compatible `k`-points. -/
theorem common_point_of_injective (f : A →ₐ[k] B) (g : A →ₐ[k] C)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (u : B →ₐ[k] k) (v : C →ₐ[k] k), u.comp f = v.comp g := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A B C hf hg
  have : Algebra.FiniteType A C := Algebra.FiniteType.of_restrictScalars_finiteType k A C
  have : Algebra.FiniteType k (B ⊗[A] C) := Algebra.FiniteType.trans (R := k) (S := B) inferInstance inferInstance
  obtain ⟨p⟩ := exists_point k (B ⊗[A] C)
  let l : B →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeLeft
  let r : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  refine ⟨p.comp (l.restrictScalars k), p.comp (r.restrictScalars k), ?_⟩
  ext a
  exact congrArg p ((l.commutes a).trans (r.commutes a).symm)

omit [IsAlgClosed k] [IsDomain B] [Algebra.FiniteType k B] in
private theorem factor_of_ker (f : A →ₐ[k] B) {I : Ideal A} (h : RingHom.ker f = I) :
    ∃ u : A ⧸ I →ₐ[k] B, Function.Injective u ∧ ∀ a, u (Ideal.Quotient.mk I a) = f a := by
  subst I
  exact ⟨Ideal.kerLiftAlg f, Ideal.kerLiftAlg_injective f,
    Ideal.kerLiftAlg_mk f⟩

/-- If `ker f = ker g`, the two parametrized families have a common `k`-point. -/
theorem common_point_of_ker_eq (f : A →ₐ[k] B) (g : A →ₐ[k] C)
    (h : RingHom.ker f = RingHom.ker g) :
    ∃ (u : B →ₐ[k] k) (v : C →ₐ[k] k), u.comp f = v.comp g := by
  obtain ⟨f', hf', ef⟩ := factor_of_ker f h
  obtain ⟨g', hg', eg⟩ := factor_of_ker g rfl
  obtain ⟨u, v, huv⟩ := common_point_of_injective f' g' hf' hg'
  refine ⟨u, v, ?_⟩
  ext a
  change u (f a) = v (g a)
  rw [← ef, ← eg]
  exact DFunLike.congr_fun huv _

end CatLib.Affine
