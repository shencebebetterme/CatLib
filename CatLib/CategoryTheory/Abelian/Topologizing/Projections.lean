/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:20:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.Closure

/-! # Canonical projections for an abelian category spanned by disjoint subcategories -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}

variable {ι : Type*} {P : ι → Topologizing M}

theorem Through.orthogonal {i j : ι} (d : Separated P) (e : i ≠ j)
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : (P i).Through f) (t : (P j).Through g) :
    f ≫ g = 0 := by
  obtain ⟨A,p,a,b,rfl⟩ := h
  rw [assoc,(d e).zero _ p (t.pre b),comp_zero]

structure Decomposition (P : ι → Topologizing M) : Prop where
  separated : Separated P
  total (X : M) : Span P X

namespace Decomposition
variable (D : Decomposition P)
include D

theorem exists_projection (i : ι) (X : M) :
    ∃ e : X ⟶ X, (P i).Through e ∧
      (∀ ⦃Y⦄ (f : X ⟶ Y), (P i).Through f → e ≫ f = f) ∧
      (∀ ⦃Y⦄ (f : Y ⟶ X), (P i).Through f → f ≫ e = f) := by
  classical
  obtain ⟨s,u,h,t⟩ := D.total X
  obtain ⟨v,p,q⟩ := Supported.expand s (insert i s) (Finset.subset_insert _ _) u h
  rw [t] at q
  refine ⟨v i,p _ (Finset.mem_insert_self _ _),?_,?_⟩
  · intro Y f a
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_insert_self i s)
      (fun j m e => Through.orthogonal D.separated e (p j m) a)).symm.trans
        (by rw [← Preadditive.sum_comp,q,id_comp])
  · intro Y f a
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_insert_self i s)
      (fun j m e => Through.orthogonal D.separated (Ne.symm e) a (p j m))).symm.trans
        (by rw [← Preadditive.comp_sum,q,comp_id])

def π (i : ι) : 𝟭 M ⟶ 𝟭 M where
  app X := (D.exists_projection i X).choose
  naturality {X Y} f := by
    have a := (D.exists_projection i X).choose_spec
    have b := (D.exists_projection i Y).choose_spec
    exact (a.2.1 _ (b.1.pre f)).symm.trans ((assoc _ _ _).symm.trans (b.2.2 _ (a.1.comp f)))

theorem through (i : ι) (X : M) : (P i).Through ((D.π i).app X) :=
  (D.exists_projection i X).choose_spec.1

theorem absorb (i : ι) (f : X ⟶ Y) (h : (P i).Through f) :
    (D.π i).app X ≫ f = f := (D.exists_projection i X).choose_spec.2.1 f h

theorem idem (i : ι) (X : M) : (D.π i).app X ≫ (D.π i).app X = (D.π i).app X :=
  D.absorb i _ (D.through i X)

theorem orthogonal {i j : ι} (e : i ≠ j) (X : M) : (D.π i).app X ≫ (D.π j).app X = 0 :=
  Through.orthogonal D.separated e (D.through i X) (D.through j X)

theorem grade (i : ι) (X : M) : (D.π i).app X = 𝟙 X ↔ (P i).obj X := by
  constructor
  · intro e
    exact through_id.mp (e ▸ D.through i X)
  · intro h
    exact (comp_id _).symm.trans (D.absorb i _ (through_id.mpr h))

theorem sum (X : M) : ∃ s : Finset ι, ∑ i ∈ s, (D.π i).app X = 𝟙 X := by
  classical
  obtain ⟨s,u,h,t⟩ := D.total X
  refine ⟨s,(Finset.sum_congr rfl ?_).trans t⟩
  intro i m
  have k := congrArg (fun a => (D.π i).app X ≫ a) t
  erw [comp_id,Preadditive.comp_sum,Finset.sum_eq_single_of_mem i m
    (fun j n e => Through.orthogonal D.separated (Ne.symm e) (D.through i X) (h j n))] at k
  exact k.symm.trans (D.absorb i _ (h i m))

end Decomposition
end CatLib.Topologizing
