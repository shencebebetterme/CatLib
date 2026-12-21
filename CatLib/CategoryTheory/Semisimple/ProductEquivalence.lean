/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:30:20 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.ProductModules

/-! # Every module over a finite product of fields splits by the coordinate idempotents -/
@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

open scoped ModuleCat
variable (k I : Type u) [Field k] [Fintype I]

variable {k I} (X : FGModuleCat.{u} (I → k))
local instance : Module k X := Module.compHom X (algebraMap k (I → k))
local instance : FiniteDimensional k X := moduleFiber_obj_finite k (I → k) X

def eigenspace (i : I) : Submodule k X where
  carrier := { x | ∀ r : I → k, r • (x : X) = (algebraMap k (I → k) (r i)) • (x : X) }
  add_mem' {x y} h g r := by rw [smul_add,h r,g r,smul_add]
  zero_mem' r := by rw [smul_zero,smul_zero]
  smul_mem' a x h r := by
    change r • (algebraMap k (I → k) a • (x : X)) =
      algebraMap k (I → k) (r i) • (algebraMap k (I → k) a • (x : X))
    rw [smul_comm,smul_comm (algebraMap k (I → k) (r i)),h r]

def grades : GradedVec k I :=
  ⟨Discrete.functor (fun i => ModuleCat.of k (eigenspace X i)),
    Set.toFinite _,fun i => inferInstanceAs (FiniteDimensional k (eigenspace X i))⟩

def merge : sections k I (grades X) →ₗ[I → k] X where
  toFun x := ∑ i, (x i : eigenspace X i).val
  map_add' x y := by simp only [← Finset.sum_add_distrib]; rfl
  map_smul' r x := by
    rw [RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => ((x i : eigenspace X i).property r).symm

variable [DecidableEq I]

def piece (x : X) (i : I) : eigenspace X i :=
  ⟨delta k i • x,fun r => by
    rw [← mul_smul,← mul_smul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [delta,Pi.single_eq_of_ne h]⟩

theorem merge_piece (x : X) : merge X (piece X x) = x := by
  change ∑ i, delta k i • x = _
  have h : ∑ i : I, delta k i = 1 := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [delta]
    · intro i _ ne
      exact Pi.single_eq_of_ne ne.symm _
    · simp
  rw [← Finset.sum_smul,h,one_smul]

theorem piece_merge (x : sections k I (grades X)) : piece X (merge X x) = x := by
  funext i
  apply Subtype.ext
  change delta k i • (∑ j, ((x j : eigenspace X j).val : X)) = _
  rw [Finset.smul_sum,Finset.sum_eq_single i]
  · rw [(x i : eigenspace X i).property]
    simp [delta]
  · intro j _ ne
    rw [(x j : eigenspace X j).property]
    simp [delta,Pi.single_eq_of_ne ne]
  · simp

instance bundle_essSurj : (bundle k I).EssSurj where
  mem_essImage X := by
    let e : (bundle k I).obj (grades X) ≃ₗ[I → k] X :=
      LinearEquiv.ofBijective (merge X) ⟨Function.LeftInverse.injective (piece_merge X),
        Function.RightInverse.surjective (merge_piece X)⟩
    exact ⟨grades X,⟨e.toFGModuleCatIso⟩⟩

variable (k I)
def productEquivalence : GradedVec k I ≌ FGModuleCat.{u} (I → k) :=
  by
    let : (bundle k I).IsEquivalence := {}
    exact (bundle k I).asEquivalence

instance product_linear : (productEquivalence k I).functor.Linear k := bundle_linear k I

end CatLib.GradedVec
