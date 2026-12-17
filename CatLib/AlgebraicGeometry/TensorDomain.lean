/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:56:34 +08:00
-/
module

public import CatLib.AlgebraicGeometry.DenseSpecialization
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Adjoin.FGBaseChange
public import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! # Products of integral affine schemes over an algebraically closed field

For a pair of nonzero tensors we may restrict the second factor to a
finite type subalgebra. Expanding both tensors in independent directions
of the first factor gives an open set on which both specializations are
nonzero. This argument needs no finite generation of either algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open scoped TensorProduct

/-- Expand a tensor in finitely many independent directions of its first factor. -/
theorem tensor_expansion {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (x : M ⊗[k] N) :
    ∃ (n : ℕ) (b : Fin n → M) (y : Fin n → N),
      LinearIndependent k b ∧ x = ∑ i, b i ⊗ₜ[k] y i := by
  classical
  obtain ⟨m,v,w,rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  let V := Submodule.span k (Set.range v)
  have : FiniteDimensional k V := FiniteDimensional.span_of_finite k (Set.finite_range _)
  let b := Module.finBasis k V
  let u (i : Fin m) : V := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨_,V.subtype ∘ b,fun j => ∑ i, b.repr (u i) j • w i,
    b.linearIndependent.map' V.subtype V.ker_subtype, ?_⟩
  simp only [TensorProduct.tmul_sum,← TensorProduct.smul_tmul, Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg V.subtype (b.sum_repr (u i))
  simp only [map_sum,map_smul] at h
  rw [← TensorProduct.sum_tmul,h]
  rfl

variable {k : Type*} [Field k] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]

/-- Specialize the second factor at a point of its spectrum. -/
def specializeRight (p : B →ₐ[k] k) : A ⊗[k] B →ₐ[k] A :=
  Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp p)
    (fun _ _ => Commute.all _ _)

theorem specializeRight_tmul (p : B →ₐ[k] k) (a : A) (b : B) :
    specializeRight p (a ⊗ₜ[k] b) = p b • a := by
  change a * algebraMap k A (p b) = _
  rw [mul_comm,Algebra.smul_def]

/-- A nonzero tensor remains nonzero off one proper closed subset. -/
theorem specializeRight_ne_zero {x : A ⊗[k] B} (h : x ≠ 0) :
    ∃ b : B, b ≠ 0 ∧ ∀ p : B →ₐ[k] k, p b ≠ 0 → specializeRight p x ≠ 0 := by
  obtain ⟨n,v,w,li,rfl⟩ := tensor_expansion x
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! e
    exact h (by simp [e])
  refine ⟨w j,hj,fun p hp eq => hp ?_⟩
  simp only [map_sum,specializeRight_tmul] at eq
  exact Fintype.linearIndependent_iff.mp li (fun i => p (w i)) eq j

variable [IsAlgClosed k] [IsDomain A] [IsDomain B]

theorem tensor_mul_ne_zero_of_finiteType [Algebra.FiniteType k B]
    {x y : A ⊗[k] B} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  obtain ⟨b,hb,hx'⟩ := specializeRight_ne_zero hx
  obtain ⟨c,hc,hy'⟩ := specializeRight_ne_zero hy
  obtain ⟨p,hp⟩ := exists_point_ne_zero k B (mul_ne_zero hb hc)
  rw [map_mul] at hp
  intro h
  exact mul_ne_zero (hx' p (left_ne_zero_of_mul hp)) (hy' p (right_ne_zero_of_mul hp))
    ((map_mul (specializeRight p) _ _).symm.trans ((congrArg _ h).trans (map_zero _)))

/-- No finite type hypotheses are needed for integrality of the product. -/
theorem tensor_isDomain (k A B : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B] :
    IsDomain (A ⊗[k] B) := by
  classical
  have : NoZeroDivisors (A ⊗[k] B) := by
    constructor
    intro x y h
    by_contra! hne
    obtain ⟨s,hs⟩ := TensorProduct.exists_finset x
    obtain ⟨t,ht⟩ := TensorProduct.exists_finset y
    let D := Algebra.adjoin k (↑((s ∪ t).image Prod.snd) : Set B)
    have : Algebra.FiniteType k D :=
      (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
    have mem (r : Finset (A × B)) (hr : r ⊆ s ∪ t) :
        (∑ i ∈ r, i.1 ⊗ₜ[k] i.2) ∈ D.baseChange A := by
      apply Subalgebra.sum_mem
      intro i hi
      exact Subalgebra.tmul_mem_baseChange
        (Algebra.subset_adjoin (Finset.mem_image_of_mem _ (hr hi))) _
    have e : Function.Injective (Algebra.TensorProduct.map (AlgHom.id A A) D.val) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    obtain ⟨a,ha⟩ := (show x ∈ D.baseChange A from hs.symm ▸ mem s Finset.subset_union_left)
    obtain ⟨b,hb⟩ := (show y ∈ D.baseChange A from ht.symm ▸ mem t Finset.subset_union_right)
    clear hs ht
    subst x y
    apply tensor_mul_ne_zero_of_finiteType
      (show a ≠ 0 from fun h => hne.1 (h ▸ map_zero _))
      (show b ≠ 0 from fun h => hne.2 (h ▸ map_zero _))
    exact e ((map_mul _ _ _).trans (h.trans (map_zero _).symm))
  exact NoZeroDivisors.to_isDomain _

end CatLib.Affine
