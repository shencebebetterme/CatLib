/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:25:55 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.InnerCompletion
public import CatLib.FusionCategory.Finiteness.ModuleTables

/-! # Integral Gram matrices from inner inverses

For a finite family of objects in a Hom-finite linear category, if every
arrow has an inner inverse, the Hom dimensions admit a simultaneous
nonnegative integral Gram factorization. No kernels or sums need exist
in the original category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Idempotents AdditiveEnvelope
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable (k : Type*) [Field k] [IsAlgClosed k] {ι : Type*} [Fintype ι]

section Semisimple
attribute [local instance] Abelian.hasFiniteBiproducts

theorem hom_gram {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]
    (F : ι → C) (ss : ∀ i, IsFiniteSemisimple (F i)) :
    ∃ (n : ℕ) (P : ι → Fin n → ℕ), ∀ i j,
      Module.finrank k (F i ⟶ F j) = ∑ t, P i t * P j t := by
  choose m v e using fun i => (ss i).exists_rep_decomposition
  let L := Set.range (fun a : Σ i, Fin (m i) => v a.1 a.2)
  let := Fintype.ofFinite L
  let E := (Fintype.equivFin L).symm
  let p (i : ι) (s : L) := Module.finrank k (s.val.rep ⟶ F i)
  refine ⟨_, fun i t => p i (E t), fun i j => ?_⟩
  rw [E.sum_comp (fun t => p i t * p j t)]
  let h (a : Fin (m j)) : L := ⟨v j a, ⟨⟨j,a⟩,rfl⟩⟩
  have count (s : L) : p j s = ∑ a, if s = h a then 1 else 0 := by
    simpa only [p, Functor.id_obj, simpleClass_hom_finrank, Subtype.ext_iff, h] using!
      hom_finrank_map_of_decomposition k (e j).some (𝟭 C) s.val.rep
  erw [hom_finrank_map_of_decomposition k (e j).some (𝟭 C) (F i)]
  simp_rw [count, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ => ((ss i).finrank_simple_swap k (v j a)).symm

end Semisimple

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem hom_gram_of_inner {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (inv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g, f ≫ g ≫ f = f)
    (F : ι → C) : ∃ (n : ℕ) (P : ι → Fin n → ℕ), ∀ i j,
      Module.finrank k (F i ⟶ F j) = ∑ t, P i t * P j t := by
  let K := Karoubi (Mat_ C)
  let J := inclusion C
  have schur := schur_of_inner inv
  let (X : K) : FiniteDimensional k (X ⟶ X) := AdditiveEnvelope.finite_hom k X X
  let := SchurOnIndecomposables.abelian k schur
  have ss : ∀ X : K, IsFiniteSemisimple X := SchurOnIndecomposables.semisimple k schur
  let : LocallyFinite k K := {
    hom_finite := AdditiveEnvelope.finite_hom k
    finite_length X := (ss X).hasFiniteLength }
  obtain ⟨n,P,p⟩ := hom_gram k (fun i => J.obj (F i)) fun _ => ss _
  refine ⟨n,P,fun i j => ?_⟩
  let e := LinearEquiv.ofBijective (J.mapLinearMap k (X := F i) (Y := F j))
    ((Functor.FullyFaithful.ofFullyFaithful J).map_bijective _ _)
  exact e.finrank_eq.trans (p i j)

end CatLib
