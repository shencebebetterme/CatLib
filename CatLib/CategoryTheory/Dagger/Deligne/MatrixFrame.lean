/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:29:02 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Frame
public import CatLib.CategoryTheory.Dagger.Deligne.Matrices

/-! # Orthogonal frames for finite sums -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Classical
namespace DaggerFrame
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

variable {I : Type*} {S : I → C} (A : DaggerFrame S)

open CStarCategory Limits
local notation "J" => Mat_.embedding C

def rows (M : Mat_ C) : Resolution (fun i => (J).obj (M.X i)) M where
  incl i _ j := (𝟙 M) i j
  proj i j _ := (𝟙 M) j i
  self i := by
    funext a b
    change (𝟙 M ≫ 𝟙 M) i i = _
    rw [Category.id_comp, Mat_.id_apply_self]
    exact (Mat_.id_apply_self ((J).obj (M.X i)) a).symm
  other {i j} h := by
    funext a b
    change (𝟙 M ≫ 𝟙 M) i j = _
    rw [Category.id_comp, Mat_.id_apply_of_ne _ _ _ h]
    rfl
  total := by
    funext i j
    rw [Finset.sum_apply,Finset.sum_apply]
    refine Eq.trans ?_ (congrFun (congrFun (Category.id_comp (𝟙 M)) i) j)
    rw [Mat_.comp_apply]
    apply Finset.sum_congr rfl
    intro l _
    change (∑ _ : PUnit, (𝟙 M) i l ≫ (𝟙 M) l j) = _
    simp

def matLabel (M : Mat_ C) (a : Σ i, A.index (M.X i)) : I := A.label _ a.2

def matParts (M : Mat_ C) : Resolution ((J).obj ∘ S ∘ A.matLabel M) M where
  incl a := (J).map ((A.parts _).incl a.2) ≫ (rows M).incl a.1
  proj a := (rows M).proj a.1 ≫ (J).map ((A.parts _).proj a.2)
  self a := by
    rw [Category.assoc,← Category.assoc ((rows M).incl _),(rows M).self,Category.id_comp,
      ← Functor.map_comp,(A.parts _).self]
    exact (J).map_id _
  other {a b} h := by
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    dsimp only
    rw [Category.assoc,← Category.assoc ((rows M).incl _)]
    by_cases t : i = j
    · subst j
      rw [(rows M).self,Category.id_comp,← Functor.map_comp,
        (A.parts _).other (fun e => h (by cases e; rfl)),Functor.map_zero]
    rw [(rows M).other t,zero_comp,comp_zero]
  total := by
    rw [Fintype.sum_sigma]
    simp only [Category.assoc,← Preadditive.comp_sum]
    simp only [← Category.assoc ((J).map _),← Functor.map_comp,← Preadditive.sum_comp,
      ← Functor.map_sum,(A.parts _).total,CategoryTheory.Functor.map_id,Category.id_comp,(rows M).total]

def entry (X : C) : ((J).obj X ⟶ (J).obj X) ≃ₗ[ℂ] (X ⟶ X) where
  toFun f := f PUnit.unit PUnit.unit
  invFun f := (J).map f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [DaggerLinear C]

theorem row_dagger (M : Mat_ C) (i : M.ι) :
    dagger ((rows M).proj i) = (rows M).incl i := by
  funext a j
  exact congrFun (congrFun (DaggerCategory.dagger_id M) i) j

def matrixFrame : DaggerFrame ((J).obj ∘ S) where
  scalar i := (entry _).trans (A.scalar i)
  restore i f := by
    apply (entry (S i)).injective
    dsimp only [Function.comp_apply]
    rw [map_smul,show entry (S i) (𝟙 _) = 𝟙 _ from Mat_.id_apply_self ((J).obj (S i)) PUnit.unit]
    exact A.restore _ _
  disjoint h f := by funext a b; exact A.disjoint h (f a b)
  index M := Σ i, A.index (M.X i)
  label := A.matLabel
  parts := A.matParts
  adjoint M a := by
    change dagger ((rows M).proj a.1 ≫ (J).map ((A.parts _).proj a.2)) = _
    rw [DaggerCategory.dagger_comp,row_dagger]
    change (J).map (dagger ((A.parts _).proj a.2)) ≫ _ = _
    rw [A.adjoint]
    rfl

end DaggerFrame
end CatLib
