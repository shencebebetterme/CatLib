/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:31:27 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.CorestrictionEmbedding
public import CatLib.HopfAlgebra.FundamentalCoalgebra
public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-! # Finite stages of comodule categories

Finite-dimensional subcoalgebras cover every finite comodule. Over a
tensor product of coalgebras we may take these subcoalgebras to be tensor
products of finite-dimensional subcoalgebras of the two factors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorProduct
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B]

namespace FiniteSubcoalgebra
variable [Coalgebra k A] [Coalgebra k B]
    (S : FiniteSubcoalgebra k A) (T : FiniteSubcoalgebra k B)

/-- The tensor product of the two inclusions. -/
def tensorSubtype : S.val ⊗[k] T.val →ₗc[k] A ⊗[k] B :=
  Coalgebra.TensorProduct.map S.subtype T.subtype

theorem tensorSubtype_linear :
    (tensorSubtype S T).toLinearMap = TensorProduct.map S.val.subtype T.val.subtype :=
  TensorProduct.ext' fun _ _ => rfl

theorem tensorSubtype_injective : Function.Injective (tensorSubtype S T) := by
  change Function.Injective (tensorSubtype S T).toLinearMap
  rw [tensorSubtype_linear]
  exact TensorProduct.map_injective_of_flat_flat _ _
    S.val.subtype_injective T.val.subtype_injective

theorem tensorSubtype_range_mono {S S' : FiniteSubcoalgebra k A} {T T' : FiniteSubcoalgebra k B}
    (hs : S ≤ S') (ht : T ≤ T') :
    LinearMap.range (tensorSubtype S T).toLinearMap ≤
      LinearMap.range (tensorSubtype S' T').toLinearMap := by
  rw [tensorSubtype_linear, tensorSubtype_linear]
  exact TensorProduct.range_mapIncl_mono hs ht

theorem exists_tensor_mem (z : A ⊗[k] B) :
    ∃ (S : FiniteSubcoalgebra k A) (T : FiniteSubcoalgebra k B),
      z ∈ LinearMap.range (tensorSubtype S T).toLinearMap := by
  induction z with
  | tmul a b =>
    obtain ⟨S,hs⟩ := exists_mem k a
    obtain ⟨T,ht⟩ := exists_mem k b
    exact ⟨S,T,(⟨a,hs⟩ : S.val) ⊗ₜ[k] (⟨b,ht⟩ : T.val), rfl⟩
  | add x y hx hy =>
    obtain ⟨S,T,h⟩ := hx
    obtain ⟨S',T',h'⟩ := hy
    exact ⟨S ⊔ S', T ⊔ T', Submodule.add_mem _
      (tensorSubtype_range_mono le_sup_left le_sup_left h)
      (tensorSubtype_range_mono le_sup_right le_sup_right h')⟩

end FiniteSubcoalgebra

namespace FiniteRightComodule
open FiniteSubcoalgebra

variable [Coalgebra k A]

/-- A finite comodule descends to one member of a directed family
of coalgebra embeddings covering the coefficient coalgebra. -/
theorem exists_corestrict_of_directed {I : Type*} [SemilatticeSup I] [OrderBot I]
    {C : I → Type u} [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, Coalgebra k (C i)]
    (f : ∀ i, C i →ₗc[k] A) (inj : ∀ i, Function.Injective (f i))
    (mono : Monotone (fun i => LinearMap.range (f i).toLinearMap))
    (cover : ∀ a : A, ∃ i, a ∈ LinearMap.range (f i).toLinearMap)
    (X : FiniteRightComodule k A) : ∃ i, (corestrict (f i)).essImage X := by
  let P (i : I) := LinearMap.range ((f i).toLinearMap.lTensor X.obj)
  have pm : Monotone P := fun _ _ h => TensorProduct.range_map_mono le_rfl (mono h)
  have hc (z : X.obj ⊗[k] A) : ∃ i, z ∈ P i := by
    induction z with
    | tmul x a =>
      obtain ⟨i,b,rfl⟩ := cover a
      exact ⟨i, x ⊗ₜ[k] b, rfl⟩
    | add x y hx hy =>
      obtain ⟨i,hi⟩ := hx
      obtain ⟨j,hj⟩ := hy
      exact ⟨i ⊔ j, Submodule.add_mem _ (pm le_sup_left hi) (pm le_sup_right hj)⟩
  let b := Module.finBasis k X.obj
  choose t ht using fun j => hc (X.coaction.coact (b j))
  refine ⟨Finset.univ.sup t, corestrict_essImage _ (inj _) X ?_⟩
  intro x
  rw [← b.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (pm (Finset.le_sup (f := t) (Finset.mem_univ j)) (ht j))

/-- Every finite comodule comes from a finite-dimensional subcoalgebra. -/
theorem exists_finite_stage (X : FiniteRightComodule k A) :
    ∃ S : FiniteSubcoalgebra k A, (corestrict S.subtype).essImage X :=
  exists_corestrict_of_directed (C := fun S : FiniteSubcoalgebra k A => S.val)
    (fun S => S.subtype) (fun S => S.val.subtype_injective)
    (fun _ _ h => by simpa [subtype] using h)
    (fun a => by obtain ⟨S,h⟩ := exists_mem k a; exact ⟨S,⟨a,h⟩,rfl⟩) X

variable [Coalgebra k B]

/-- Finite stages for the tensor coalgebra in Proposition 1.11.2(iii). -/
theorem exists_finite_tensor_stage (X : FiniteRightComodule k (A ⊗[k] B)) :
    ∃ (S : FiniteSubcoalgebra k A) (T : FiniteSubcoalgebra k B),
      (corestrict (tensorSubtype S T)).essImage X := by
  let I := FiniteSubcoalgebra k A × FiniteSubcoalgebra k B
  obtain ⟨⟨S,T⟩,h⟩ := exists_corestrict_of_directed
    (C := fun i : I => i.1.val ⊗[k] i.2.val)
    (fun i => tensorSubtype i.1 i.2) (fun i => tensorSubtype_injective i.1 i.2)
    (fun i j h => by
      change i.1 ≤ j.1 ∧ i.2 ≤ j.2 at h
      exact tensorSubtype_range_mono h.1 h.2)
    (fun z => by obtain ⟨S,T,h⟩ := exists_tensor_mem z; exact ⟨(S,T),h⟩) X
  exact ⟨S,T,h⟩

end FiniteRightComodule
end CatLib
