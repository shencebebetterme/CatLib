/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:40:32 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.CoverBound

/-! # Trivial intersection and equality of dimensions force matching of covers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace FiniteFactorization.Disjoint

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

variable (d : Disjoint (k := k) i j)


include d
local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C
local notation "R" => SimpleProjectiveCovers.choose k B

/-- No exactness assumption is needed for the product bound. In the case
of equality, the products of covers exhaust the ambient covers. -/
theorem dimension_matching :
    globalFPDim k A * globalFPDim k C ≤ globalFPDim k B ∧
    (globalFPDim k B = globalFPDim k A * globalFPDim k C → Matching (k := k) i j) := by
  let := FiniteAbelianCategory.finite_simples (C := A) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := B) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass B)
  let := Fintype.ofFinite (SimpleClass C)
  let S := Finset.univ.map d.labels
  let w (s : SimpleClass B) := fpDim k s.rep * fpDim k ((R).obj s)
  let U (a : SimpleClass A × SimpleClass C) := i.obj ((P).obj a.1) ⊗ j.obj ((Q).obj a.2)
  let v (a : SimpleClass A × SimpleClass C) := fpDim k (d.labels a).rep * fpDim k (U a)
  have pos (s : SimpleClass B) : 0 < w s := mul_pos (fpDim_of_nonzero k (Simple.not_isZero _))
    (fpDim_of_nonzero k (((R).isCover s).indecomposable k).1)
  have base : ∑ a, v a = globalFPDim k A * globalFPDim k C := by
    rw [globalFPDim_eq_sum,globalFPDim_eq_sum,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp only [v,U]
    rw [fpDim_iso k (d.repIso (x,y)),fpDim_tensor,fpDim_tensor,
      (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
      (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k,
      (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
      (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k]
    exact mul_mul_mul_comm _ _ _ _
  have le (a : SimpleClass A × SimpleClass C) : v a ≤ w (d.labels a) := by
    obtain ⟨f,hf⟩ := d.cover_epi a
    exact mul_le_mul_of_nonneg_left (fpDim_le_of_epi k f)
      (fpDim_of_nonzero k (Simple.not_isZero _)).le
  have pairs : ∑ a, v a ≤ ∑ s ∈ S, w s := by
    unfold S
    rw [Finset.sum_map]
    exact Finset.sum_le_sum fun a _ => le a
  have all : ∑ s ∈ S, w s ≤ ∑ s, w s :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun s _ _ => (pos s).le)
  rw [← base,globalFPDim_eq_sum]
  refine ⟨pairs.trans all,fun eq => ?_⟩
  have onto : Function.Surjective d.labels := by
    intro s
    have mem : s ∈ S := by
      by_contra n
      exact (Finset.sum_lt_sum_of_subset (f := w) (Finset.subset_univ S) (Finset.mem_univ s)
        n (pos s) (fun t _ _ => (pos t).le)).not_ge (eq.le.trans pairs)
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp mem
    exact ⟨a,ha⟩
  refine ⟨Equiv.ofBijective d.labels ⟨d.labels.injective,onto⟩,fun a => ⟨⟨d.repIso a⟩,?_⟩⟩
  have same := le_antisymm pairs (all.trans eq.le)
  unfold S at same
  rw [Finset.sum_map] at same
  have h := (Finset.sum_eq_sum_iff_of_le (fun a _ => le a)).mp same a (Finset.mem_univ _)
  obtain ⟨f,hf⟩ := d.cover_epi a
  have := isIso_of_epi_of_fpDim_eq k f (mul_left_cancel₀
    (fpDim_of_nonzero k (Simple.not_isZero (d.labels a).rep)).ne' h.symm)
  exact ⟨asIso f⟩

end FiniteFactorization.Disjoint
end CatLib
