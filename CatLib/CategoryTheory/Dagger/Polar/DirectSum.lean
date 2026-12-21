/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:52:30 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Equivalence

/-! # Orthogonalizing finite direct sums without an abelian hypothesis -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

open Limits

theorem Positive.add {a b : X ⟶ X} (h : Positive a) (k : Positive b) :
    Positive (a + b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  obtain ⟨c,t⟩ := add_square u v
  exact ⟨c,t⟩

theorem Positive.sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X))
    (h : ∀ i, Positive (f i)) : Positive (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (h _).add ih

structure Resolution {ι : Type*} (S : ι → C) [Fintype ι] (X : C) where
  proj (i : ι) : X ⟶ S i
  incl (i : ι) : S i ⟶ X
  self (i : ι) : incl i ≫ proj i = 𝟙 _
  other {i j : ι} : i ≠ j → incl i ≫ proj j = 0
  total : ∑ i, proj i ≫ incl i = 𝟙 _

namespace Resolution
variable {ι : Type*} [Fintype ι] {S : ι → C} (R : Resolution S X)

def gram := ∑ i, R.proj i ≫ dagger (R.proj i)

theorem gram_positive : Positive R.gram :=
  Positive.sum _ _ (fun _ => positive_square _)

theorem incl_gram (i : ι) : R.incl i ≫ R.gram = dagger (R.proj i) := by
  rw [gram,Preadditive.comp_sum,Fintype.sum_eq_single i]
  · rw [← Category.assoc,R.self,id_comp]
  · intro j h
    rw [← Category.assoc,R.other h.symm,zero_comp]

theorem gram_incl (i : ι) : R.gram ≫ dagger (R.incl i) = R.proj i := by
  have t := congrArg dagger (R.incl_gram i)
  rwa [DaggerCategory.dagger_comp,R.gram_positive.adjoint,DaggerCategory.dagger_dagger] at t

instance : IsIso R.gram := by
  refine ⟨∑ i, dagger (R.incl i) ≫ R.incl i,?_,?_⟩
  · simp only [Preadditive.comp_sum,← Category.assoc,R.gram_incl,R.total]
  · simp only [Preadditive.sum_comp,Category.assoc,R.incl_gram,← DaggerCategory.dagger_comp]
    have m := congrArg dagger R.total
    rw [DaggerCategory.dagger_id] at m
    let d : (X ⟶ X) →+ (X ⟶ X) :=
      ⟨⟨dagger,dagger_zero _ _⟩,dagger_add⟩
    rw [← show d (∑ i, R.proj i ≫ R.incl i) = _ from m,map_sum]
    rfl

def metric : X ≅ X := by
  let := root_iso R.gram_positive
  exact asIso (root R.gram_positive)

theorem metric_adjoint : dagger R.metric.hom = R.metric.hom :=
  (root_positive R.gram_positive).adjoint

theorem metric_sq : R.metric.hom ≫ R.metric.hom = R.gram := root_square R.gram_positive

def orthogonal : Resolution S X where
  proj i := R.metric.inv ≫ R.proj i
  incl i := R.incl i ≫ R.metric.hom
  self i := by simp [R.self]
  other h := by simp [R.other h]
  total := by
    simp only [Category.assoc,← Preadditive.comp_sum]
    simp only [← Category.assoc (R.proj _),← Preadditive.sum_comp,R.total,id_comp,Iso.inv_hom_id]

theorem orthogonal_proj (i : ι) : dagger (R.orthogonal.proj i) = R.orthogonal.incl i := by
  dsimp [orthogonal]
  rw [DaggerCategory.dagger_comp,self_adjoint_inv R.metric_adjoint,
    ← R.incl_gram,← R.metric_sq]
  simp

end Resolution

end CatLib.CStarCategory
